/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.OffQuadricWitness
import AFEquality.EnvelopeCrossing

/-! The final wall obstruction uses a segment through a relative
interior point of the wall. Both the planar and ambient domains are explicit. -/

noncomputable section
namespace AFEquality.Parabolic

open Set Metric Filter
open scoped Topology

/-- A planar affine patch supplies a nonzero ambient direction on which the
third entry passes its midpoint test. -/
theorem flat_of_planar_patch {Ω : Set (Space 3)} {K : Set (Space 2)}
    {z : Space 2} (hz : z ∈ interior K) (a : Space 3)
    (L : Space 2 →ₗ[ℝ] Space 3) (inj : Function.Injective L)
    (inside : ∀ y ∈ K, a + L y ∈ Ω) (f : Space 3 → ℝ)
    (p : Space 2 →L[ℝ] ℝ) (b : ℝ) (aff : ∀ y ∈ K, f (a + L y) = p y+b) :
    ∃ d ∈ LinearMap.range L, d ≠ 0 ∧ d ∈ flatDirectionsOn Ω f (a + L z) := by
  let e : Space 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have unit : ‖e‖ = 1 := by simp [e,EuclideanSpace.norm_single]
  have nz : e ≠ 0 := by intro h; simp [h] at unit
  obtain ⟨δ,pos,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let t := δ/2
  have ht : 0 < t := half_pos pos
  have hp : z+t • e ∈ K := sub (by rw [mem_ball,dist_eq_norm,add_sub_cancel_left,
    norm_smul,unit,mul_one,Real.norm_of_nonneg ht.le]; exact half_lt_self pos)
  have hm : z-t • e ∈ K := sub (by rw [mem_ball,dist_eq_norm,sub_sub_cancel_left,
    norm_neg,norm_smul,unit,mul_one,Real.norm_of_nonneg ht.le]; exact half_lt_self pos)
  have plus : a+L z+t • L e = a+L (z+t • e) := by simp [add_assoc]
  have minus : a+L z-t • L e = a+L (z-t • e) := by simp [add_sub_assoc]
  refine ⟨L e,⟨e,rfl⟩,fun h => nz (inj (h.trans L.map_zero.symm)),t,ht,?_,?_,?_⟩
  · exact plus.symm ▸ inside _ hp
  · exact minus.symm ▸ inside _ hm
  · rw [plus,minus,aff _ hp,aff _ hm,aff _ (interior_subset hz),map_add,map_sub]
    ring

/-- An affine third entry in a planar neighbourhood contradicts the defining
no-common-direction clause of the wall witness. -/
theorem exclude_affine_wall {Ω : Set (Space 3)} (ho : IsOpen Ω) {K : Set (Space 2)}
    {z : Space 2} (hz : z ∈ interior K) (a : Space 3)
    (L : Space 2 →ₗ[ℝ] Space 3) (inj : Function.Injective L)
    (inside : ∀ y ∈ K, a + L y ∈ Ω) {g f : Space 3 → ℝ} (cv : ConvexOn ℝ Ω g)
    (frame : LinearMap.range L ≤ Submodule.span ℝ (flatDirectionsOn Ω g (a+L z)))
    (no : ∀ d ∈ flatDirectionsOn Ω g (a+L z), d ∈ flatDirectionsOn Ω f (a+L z) → d = 0)
    (p : Space 2 →L[ℝ] ℝ) (b : ℝ) (aff : ∀ y ∈ K, f (a + L y) = p y+b) : False := by
  obtain ⟨d,plane,nz,flat⟩ := flat_of_planar_patch hz a L inj inside f p b aff
  have hx := inside _ (interior_subset hz)
  obtain ⟨q,hq⟩ := subgradOn_nonempty ho cv hx
  have dir := frame plane
  rw [flatDirectionsOn_eq_lineGerms cv hx hq,Submodule.span_eq] at dir
  exact nz (no d (by rwa [flatDirectionsOn_eq_lineGerms cv hx hq]) flat)

/-- A ball about the origin excluding off-quadric extremes excludes them in
every sufficiently small parabolic box. -/
theorem small_box_excludes_extremes {Ω K : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ}
    (origin : (0 : Space 3) ∈ K) {ρ : ℝ} (positive : 0 < ρ)
    (gap : {x | BoxExtremeAt Ω F x} ∩ thickening ρ K ⊆ {x | height x = 0}) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r, 0 < r → r ≤ δ →
      ∀ x ∈ parabolicBox r, height x ≠ 0 → ¬ BoxExtremeAt Ω F x := by
  obtain ⟨δ,pos,sub⟩ := parabolicBox_subset_nhds (isOpen_ball.mem_nhds (mem_ball_self positive) :
    ball (0 : Space 3) ρ ∈ 𝓝 0)
  exact ⟨δ,pos,fun r hr small x hx off ex =>
    off (gap ⟨ex,ball_subset_thickening origin ρ (sub r hr small hx)⟩)⟩

end AFEquality.Parabolic
