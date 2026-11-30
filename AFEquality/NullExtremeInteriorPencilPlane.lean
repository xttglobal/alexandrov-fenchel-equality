/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NullExtremeInteriorPencil

/-! Pullback of the fixed horizontal pencil direction along the chord to the
plane containing the full leaf. -/

noncomputable section
namespace AFEquality.NullExtremeInterior
open Set MeasureTheory Matrix Module
open scoped Matrix

@[simp] theorem project_atHeight (w y : Space 2) (t : ℝ) : project w (atHeight y t)=y-t • w := by
  rw [project,horizontal_atHeight,height_atHeight]

theorem continuous_project (w : Space 2) : Continuous (project w) :=
  continuous_horizontal.sub ((PiLp.continuous_apply 2 _ 2).smul continuous_const)

private def liftLine (w : Space 2) (V : Submodule ℝ (Space 2)) : V × ℝ →ₗ[ℝ] Space 3 where
  toFun z := atHeight (z.1.val+z.2 • w) z.2
  map_add' p q := by
    change atHeight _ (p.2+q.2)=atHeight _ p.2+atHeight _ q.2
    rw [←atHeight_add]; congr 1
    change p.1.val+q.1.val+(p.2+q.2) • w=_
    rw [add_smul]; abel
  map_smul' c p := by
    change atHeight _ (c*p.2)=c • atHeight _ p.2
    rw [←atHeight_smul]; congr 1
    change c • p.1.val+(c*p.2) • w=_
    rw [smul_add,mul_smul]

private theorem liftLine_project (w : Space 2) (V : Submodule ℝ (Space 2)) (z : V × ℝ) :
    project w (liftLine w V z)=z.1.val := by
  change project w (atHeight (z.1.val+z.2 • w) z.2)=_
  rw [project_atHeight,add_sub_cancel_right]

/-- The inverse image of a line under projection along a chord is exactly a two-dimensional plane, containing the chord itself. -/
theorem projected_line_plane (w : Space 2) (V : Submodule ℝ (Space 2)) (rank : finrank ℝ V=1) :
    ∃ H : Submodule ℝ (Space 3), finrank ℝ H=2 ∧ atHeight w 1∈H ∧
      ∀ d : Space 3, d∈H ↔ project w d∈V := by
  let e := liftLine w V
  have inject : Function.Injective e := by
    intro p q eq
    apply Prod.ext
    · apply Subtype.ext
      simpa only [e,liftLine_project] using congrArg (project w) eq
    · have h := congrArg (fun d : Space 3 => d 2) eq
      change atHeight (p.1.val+p.2 • w) p.2 2=atHeight (q.1.val+q.2 • w) q.2 2 at h
      simpa only [height_atHeight] using h
  have test (d : Space 3) : d∈LinearMap.range e ↔ project w d∈V := by
    constructor
    · rintro ⟨z,rfl⟩
      change project w (liftLine w V z) ∈ V
      rw [liftLine_project]; exact z.1.property
    · intro mem
      refine ⟨(⟨project w d,mem⟩,d 2),?_⟩
      change atHeight (horizontal d-d 2 • w+d 2 • w) (d 2)=d
      rw [sub_add_cancel,atHeight_horizontal]
  refine ⟨LinearMap.range e,?_,(test _).mpr ?_,test⟩
  · rw [LinearMap.finrank_range_of_inj inject,finrank_prod,rank,finrank_self] <;> decide
  · simp [project_atHeight]

/-- The projected null-extreme directions have a common plane along a leaf with
a rank-one affine Hessian pencil. -/
theorem leaf_directions_on_one_plane (w : Space 2) (E₀ E₁ : Matrix2) {a : ℝ} (ap : 0<a) (k : Measure ℝ)
    (charges : ∀ l r : ℝ, l<r → Ioo l r ⊆ Ioo (-a) a → 0<k (Ioo l r))
    (psd : ∀ s∈Ioo (-a) a, (pencil E₀ E₁ s).PosSemidef)
    (d : ℝ → Space 3) (cont : ContinuousOn (fun s => project w (d s)) (Ioo (-a) a))
    (non : ∀ s∈Ioo (-a) a, project w (d s)≠0)
    (rep : ∀ᵐ s ∂k.restrict (Ioo (-a) a), ∃ r>0, ∀ i j,
      pencil E₀ E₁ s i j=r*project w (d s) i*project w (d s) j) :
    ∃ H : Submodule ℝ (Space 3), finrank ℝ H=2 ∧ atHeight w 1∈H ∧ ∀ s∈Ioo (-a) a, d s∈H := by
  obtain ⟨V,rk,inc⟩ := directions_on_one_line E₀ E₁ ap k charges psd _ cont non rep
  obtain ⟨H,rH,axis,test⟩ := projected_line_plane w V rk
  exact ⟨H,rH,axis,fun s hs => (test _).mpr (inc s hs)⟩

/-- An affine plane contains the whole chord through the label y and every
partner ruling on the open leaf. -/
theorem leaf_rulings_in_one_affine_plane (w : Space 2 → Space 2) (y : Space 2) (E₀ E₁ : Matrix2)
    {a : ℝ} (ap : 0<a) (k : Measure ℝ)
    (charges : ∀ l r : ℝ, l<r → Ioo l r ⊆ Ioo (-a) a → 0<k (Ioo l r))
    (psd : ∀ s∈Ioo (-a) a, (pencil E₀ E₁ s).PosSemidef)
    (d : ℝ → Space 3) (cont : ContinuousOn (fun s => project (w y) (d s)) (Ioo (-a) a))
    (non : ∀ s∈Ioo (-a) a, project (w y) (d s)≠0)
    (rep : ∀ᵐ s ∂k.restrict (Ioo (-a) a), ∃ r>0, ∀ i j,
      pencil E₀ E₁ s i j=r*project (w y) (d s) i*project (w y) (d s) j) :
    ∃ A : AffineSubspace ℝ (Space 3), finrank ℝ A.direction=2 ∧ (∀ s, chartPoint w y s ∈ A) ∧
      ∀ s∈Ioo (-a) a, AffineSubspace.mk' (chartPoint w y s) (ℝ ∙ d s) ≤ A := by
  obtain ⟨H,rank,axis,field⟩ := leaf_directions_on_one_plane (w y) E₀ E₁ ap k charges psd d cont non rep
  let base := atHeight y 0
  let A := AffineSubspace.mk' base H
  have along (s : ℝ) : chartPoint w y s-base∈H := by
    rw [chartPoint_eq_line]; change base+s • atHeight (w y) 1-base∈H
    rw [add_sub_cancel_left]; exact H.smul_mem s axis
  have dir : A.direction=H := AffineSubspace.direction_mk' base H
  refine ⟨A,by rw [dir]; exact rank,fun s => AffineSubspace.mem_mk'.mpr (along s),?_⟩
  intro s hs z hz
  have sub : ℝ ∙ d s ≤ H := (Submodule.span_singleton_le_iff_mem ..).mpr (field s hs)
  have tangent := sub (AffineSubspace.mem_mk'.mp hz)
  apply AffineSubspace.mem_mk'.mpr
  change z-base∈H
  rw [show z-base=(z-chartPoint w y s)+(chartPoint w y s-base) by abel]
  exact H.add_mem tangent (along s)

end AFEquality.NullExtremeInterior
