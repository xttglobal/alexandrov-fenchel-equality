/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NullExtremeInteriorCoordinates
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Measure.Support

/-! An affine positive-semidefinite matrix pencil has constant kernel on the interior of its parameter interval. A rank-one direction prescribed almost everywhere for a measure of full interval support therefore stays in a fixed line. -/

noncomputable section
namespace AFEquality.NullExtremeInterior
open Set MeasureTheory Matrix Module
open scoped Matrix

abbrev Matrix2 := Matrix (Fin 2) (Fin 2) ℝ
def pencil (E₀ E₁ : Matrix2) (s : ℝ) := E₀+s • E₁

private theorem affine_zero {a s A B : ℝ} (inside : s∈Ioo (-a) a)
    (non : ∀ t∈Ioo (-a) a, 0≤A+t*B) (zero : A+s*B=0) : A=0 ∧ B=0 := by
  let ε := min (s+a) (a-s)/2
  have p : 0<ε := half_pos (lt_min (by linarith [inside.1]) (sub_pos.mpr inside.2))
  have el := min_le_left (s+a) (a-s)
  have er := min_le_right (s+a) (a-s)
  have e1 : ε < s+a := by dsimp [ε]; linarith [inside.1]
  have e2 : ε < a-s := by dsimp [ε]; linarith [inside.2]
  have lt : s-ε∈Ioo (-a) a := ⟨by linarith,by linarith [inside.2]⟩
  have gt : s+ε∈Ioo (-a) a := ⟨by linarith [inside.1],by linarith⟩
  have bn : B≤0 := nonpos_of_mul_nonpos_right (by nlinarith only [non _ lt,zero] : ε*B≤0) p
  have bp : 0≤B := nonneg_of_mul_nonneg_right (by nlinarith only [non _ gt,zero] : 0≤ε*B) p
  have b := le_antisymm bn bp
  exact ⟨by simpa only [b,mul_zero,add_zero] using zero,b⟩

private theorem quad (E₀ E₁ : Matrix2) (v : Fin 2 → ℝ) (s : ℝ) :
    star v ⬝ᵥ (pencil E₀ E₁ s *ᵥ v) = star v ⬝ᵥ (E₀ *ᵥ v) + s*(star v ⬝ᵥ (E₁ *ᵥ v)) := by
  rw [pencil,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]

theorem pencil_mulVec_zero_iff (E₀ E₁ : Matrix2) {a : ℝ} (psd : ∀ s∈Ioo (-a) a, (pencil E₀ E₁ s).PosSemidef)
    {s t : ℝ} (hs : s∈Ioo (-a) a) (ht : t∈Ioo (-a) a) (v : Fin 2 → ℝ) :
    pencil E₀ E₁ s *ᵥ v=0 ↔ pencil E₀ E₁ t *ᵥ v=0 := by
  have step (u z : ℝ) (hu : u∈Ioo (-a) a) (hz : z∈Ioo (-a) a) (h : pencil E₀ E₁ u *ᵥ v=0) : pencil E₀ E₁ z *ᵥ v=0 := by
    have qq := ((psd u hu).dotProduct_mulVec_zero_iff v).mpr h
    rw [quad] at qq
    obtain ⟨A,B⟩ := affine_zero hu (fun r hr => (quad E₀ E₁ v r) ▸ (psd r hr).dotProduct_mulVec_nonneg v) qq
    apply ((psd z hz).dotProduct_mulVec_zero_iff v).mp
    rw [quad,A,B,mul_zero,add_zero]
  exact ⟨step s t hs ht,step t s ht hs⟩

theorem pencil_constant_kernel (E₀ E₁ : Matrix2) {a : ℝ} (psd : ∀ s∈Ioo (-a) a, (pencil E₀ E₁ s).PosSemidef)
    {s t : ℝ} (hs : s∈Ioo (-a) a) (ht : t∈Ioo (-a) a) :
    LinearMap.ker (pencil E₀ E₁ s).mulVecLin=LinearMap.ker (pencil E₀ E₁ t).mulVecLin := by
  ext v
  exact pencil_mulVec_zero_iff E₀ E₁ psd hs ht v

/-- Full interval support turns an almost-everywhere relation into a dense set of ordinary points. -/
theorem interval_dense_good (k : Measure ℝ) {a : ℝ}
    (charges : ∀ l r : ℝ, l<r → Ioo l r ⊆ Ioo (-a) a → 0<k (Ioo l r))
    {P : ℝ → Prop} (good : ∀ᵐ s ∂k.restrict (Ioo (-a) a), P s) :
    Ioo (-a) a ⊆ closure (Ioo (-a) a ∩ {s | P s}) := by
  intro x hx
  apply Metric.mem_closure_iff.mpr
  intro ε ep
  let δ := min ε (min (x+a) (a-x))/2
  have dp : 0<δ := half_pos (lt_min ep (lt_min (by linarith [hx.1]) (sub_pos.mpr hx.2)))
  have ie := min_le_left ε (min (x+a) (a-x))
  have il := (min_le_right ε (min (x+a) (a-x))).trans (min_le_left ..)
  have ir := (min_le_right ε (min (x+a) (a-x))).trans (min_le_right ..)
  have de : δ<ε := by dsimp [δ]; linarith
  let J := Ioo (x-δ) (x+δ)
  have sub : J ⊆ Ioo (-a) a := by
    intro y hy
    obtain ⟨yl,yr⟩ := hy
    constructor <;> dsimp [δ] at yl yr <;> linarith [hx.1,hx.2]
  have positive := charges (x-δ) (x+δ) (by linarith) sub
  letI : NeZero (k.restrict J) := ⟨fun z => positive.ne' (Measure.restrict_eq_zero.mp z)⟩
  have g : ∀ᵐ s ∂k.restrict J, P s := ae_mono (Measure.restrict_mono sub le_rfl) good
  obtain ⟨y,yj,gy⟩ := ((ae_restrict_mem (μ:=k) (s:=J) isOpen_Ioo.measurableSet).and g).exists
  exact ⟨y,⟨sub yj,gy⟩,by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [yj.1,yj.2]⟩

private theorem dot_perp_line (u v : Space 2) (nz : u≠0)
    (eq : -u 1*v 0+u 0*v 1=0) : v∈ℝ ∙ u := by
  by_cases h : u 0=0
  · have ne : u 1≠0 := by intro z; apply nz; ext i; fin_cases i <;> first | exact h | exact z
    refine Submodule.mem_span_singleton.mpr ⟨v 1/u 1,?_⟩
    have v0 : v 0=0 := (mul_eq_zero.mp (by linarith only [eq,show u 0*v 1=0 by rw [h,zero_mul]] : u 1*v 0=0)).resolve_left ne
    ext i; fin_cases i <;> simp [PiLp.smul_apply,h,v0,ne,div_mul_cancel₀]
  · refine Submodule.mem_span_singleton.mpr ⟨v 0/u 0,?_⟩
    ext i; fin_cases i
    · simp [PiLp.smul_apply,h,div_mul_cancel₀]
    · change v 0/u 0*u 1=v 1
      field_simp; linarith

/-- The direction criterion only requires equality of kernels almost everywhere. -/
theorem directions_on_one_line_of_kernel (E₀ E₁ : Matrix2) {a : ℝ} (ap : 0<a) (k : Measure ℝ)
    (charges : ∀ l r : ℝ, l<r → Ioo l r ⊆ Ioo (-a) a → 0<k (Ioo l r))
    (psd : ∀ s∈Ioo (-a) a, (pencil E₀ E₁ s).PosSemidef)
    (v : ℝ → Space 2) (cv : ContinuousOn v (Ioo (-a) a)) (non : ∀ s∈Ioo (-a) a, v s≠0)
    (good : ∀ᵐ s ∂k.restrict (Ioo (-a) a), ∀ n : Fin 2 → ℝ, pencil E₀ E₁ s *ᵥ n=0 ↔ n ⬝ᵥ (v s : Fin 2 → ℝ)=0) :
    ∃ V : Submodule ℝ (Space 2), finrank ℝ V=1 ∧ ∀ s∈Ioo (-a) a, v s∈V := by
  let I := Ioo (-a) a
  have full := interval_dense_good k charges good
  obtain ⟨x,hx⟩ := (Set.Nonempty.of_closure (s:=I ∩ _) (⟨0,full (show 0∈I from ⟨neg_lt_zero.mpr ap,ap⟩)⟩))
  let n : Fin 2 → ℝ := ![-v x 1,v x 0]
  have nx : n ⬝ᵥ (v x : Fin 2 → ℝ)=0 := by simp [n,dotProduct,Fin.sum_univ_two]; ring
  have ker := (hx.2 n).mpr nx
  have eq : EqOn (fun s => n ⬝ᵥ (v s : Fin 2 → ℝ)) (fun _ => 0) (I ∩ {s | ∀ n : Fin 2 → ℝ, pencil E₀ E₁ s *ᵥ n=0 ↔ n ⬝ᵥ (v s : Fin 2 → ℝ)=0}) :=
    fun s hs => (hs.2 n).mp ((pencil_mulVec_zero_iff E₀ E₁ psd hx.1 hs.1 n).mp ker)
  have ct : ContinuousOn (fun s => n ⬝ᵥ (v s : Fin 2 → ℝ)) I := by
    simp only [dotProduct,Fin.sum_univ_two]
    exact (((PiLp.continuous_apply 2 _ 0).comp_continuousOn cv).const_mul _).add
      (((PiLp.continuous_apply 2 _ 1).comp_continuousOn cv).const_mul _)
  have all := eq.of_subset_closure ct continuousOn_const inter_subset_left full
  have nz := non x hx.1
  refine ⟨ℝ ∙ v x,finrank_span_singleton nz,fun s hs => dot_perp_line _ _ nz ?_⟩
  simpa [n,dotProduct,Fin.sum_univ_two] using all hs

theorem directions_on_one_line (E₀ E₁ : Matrix2) {a : ℝ} (ap : 0<a) (k : Measure ℝ)
    (charges : ∀ l r : ℝ, l<r → Ioo l r ⊆ Ioo (-a) a → 0<k (Ioo l r))
    (psd : ∀ s∈Ioo (-a) a, (pencil E₀ E₁ s).PosSemidef)
    (v : ℝ → Space 2) (cv : ContinuousOn v (Ioo (-a) a)) (non : ∀ s∈Ioo (-a) a, v s≠0)
    (good : ∀ᵐ s ∂k.restrict (Ioo (-a) a), ∃ r>0, ∀ i j, pencil E₀ E₁ s i j=r*v s i*v s j) :
    ∃ V : Submodule ℝ (Space 2), finrank ℝ V=1 ∧ ∀ s∈Ioo (-a) a, v s∈V := by
  apply directions_on_one_line_of_kernel E₀ E₁ ap k charges psd v cv non
  filter_upwards [good,ae_restrict_mem isOpen_Ioo.measurableSet] with s h hs
  obtain ⟨r,rp,eq⟩ := h
  intro n
  rw [← (psd s hs).dotProduct_mulVec_zero_iff]
  have calcq : star n ⬝ᵥ (pencil E₀ E₁ s *ᵥ n)=r*(n ⬝ᵥ (v s : Fin 2 → ℝ))^2 := by
    simp [dotProduct,Matrix.mulVec,Fin.sum_univ_two,eq]; ring
  rw [calcq,mul_eq_zero,or_iff_right rp.ne',sq_eq_zero_iff]

/-- Subtype version for a direction field supplied only on the open leaf interval. -/
theorem directions_on_interval_line (E₀ E₁ : Matrix2) {a : ℝ} (ap : 0<a) (k : Measure ℝ)
    (charges : ∀ l r : ℝ, l<r → Ioo l r ⊆ Ioo (-a) a → 0<k (Ioo l r))
    (psd : ∀ s∈Ioo (-a) a, (pencil E₀ E₁ s).PosSemidef)
    (v : Ioo (-a) a → Space 2) (cv : Continuous v) (non : ∀ s, v s≠0)
    (good : ∀ᵐ s ∂k.restrict (Ioo (-a) a), ∀ hs : s∈Ioo (-a) a, ∃ r>0, ∀ i j,
      pencil E₀ E₁ s i j=r*v ⟨s,hs⟩ i*v ⟨s,hs⟩ j) :
    ∃ V : Submodule ℝ (Space 2), finrank ℝ V=1 ∧ ∀ s, v s∈V := by
  classical
  let f (s : ℝ) := if h : s∈Ioo (-a) a then v ⟨s,h⟩ else 0
  have c : ContinuousOn f (Ioo (-a) a) := continuousOn_iff_continuous_restrict.mpr (by
    apply cv.congr
    intro s
    change v s=f s.val
    simp only [f,dif_pos s.property])
  have g : ∀ᵐ s ∂k.restrict (Ioo (-a) a), ∃ r>0, ∀ i j, pencil E₀ E₁ s i j=r*f s i*f s j := by
    filter_upwards [good,ae_restrict_mem isOpen_Ioo.measurableSet] with s gs hs
    simpa only [f,dif_pos hs] using gs hs
  obtain ⟨V,rk,mem⟩ := directions_on_one_line E₀ E₁ ap k charges psd f c
    (fun s hs => by simpa only [f,dif_pos hs] using non ⟨s,hs⟩) g
  exact ⟨V,rk,fun s => by simpa only [f,dif_pos s.property] using mem s s.property⟩

end AFEquality.NullExtremeInterior
