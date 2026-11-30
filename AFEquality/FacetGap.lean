/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.DeletionMatrix
import Mathlib.Topology.Instances.Matrix

/-! Coercivity on primitive data of a fixed polytopal frame. -/

noncomputable section
open Set Matrix
open scoped Matrix
namespace AFEquality
variable {ι : Type*} [Fintype ι]

/-- A positive direction can replace the reference direction in the
primitive Alexandrov inequality, even when its coordinates represent a
difference of support functions. -/
theorem change_primitive_direction (M : Matrix ι ι ℝ) (sym : M.IsSymm) (p h : ι → ℝ)
    (rigid : ∀ x : ι → ℝ, x ⬝ᵥ (M *ᵥ p) = 0 →
      x ⬝ᵥ (M *ᵥ x) ≤ 0 ∧ (x ⬝ᵥ (M *ᵥ x) = 0 → M *ᵥ x = 0))
    (positive : 0 < h ⬝ᵥ (M *ᵥ h)) (x : ι → ℝ) (primitive : x ⬝ᵥ (M *ᵥ h) = 0) :
    x ⬝ᵥ (M *ᵥ x) ≤ 0 ∧ (x ⬝ᵥ (M *ᵥ x) = 0 → M *ᵥ x = 0) := by
  have hp : h ⬝ᵥ (M *ᵥ p) ≠ 0 := fun e => positive.not_ge (rigid h e).1
  let t := (x ⬝ᵥ (M *ᵥ p))/(h ⬝ᵥ (M *ᵥ p))
  have split : (x-t • h) ⬝ᵥ (M *ᵥ p) = 0 := by
    dsimp only [t]
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ hp,sub_self]
  have swap : h ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ h) := by
    simpa only [sym.eq] using dotProduct_transpose_mulVec M h x
  have non := (rigid _ split).1
  simp only [mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,swap,primitive,mul_zero,sub_zero,zero_sub,mul_neg,sub_neg_eq_add] at non
  have pos := mul_nonneg (sq_nonneg t) positive.le
  refine ⟨by nlinarith only [non,pos],fun hx => ?_⟩
  have zero : t = 0 := by
    by_contra ne
    nlinarith only [non,hx,mul_pos (sq_pos_of_ne_zero ne) positive]
  exact (rigid x ((div_eq_zero_iff.mp zero).resolve_right hp)).2 hx

/-- The negative quadratic form controls squared distance from the
kernel on the primitive hyperplane of any fixed frame, including when
some facet weights vanish. -/
theorem exists_primitive_matrix_gap (M : Matrix ι ι ℝ) (sym : M.IsSymm) (h : ι → ℝ)
    (rigid : ∀ x : ι → ℝ, x ⬝ᵥ (M *ᵥ h) = 0 →
      x ⬝ᵥ (M *ᵥ x) ≤ 0 ∧ (x ⬝ᵥ (M *ᵥ x) = 0 → M *ᵥ x = 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ι → ℝ, x ⬝ᵥ (M *ᵥ h) = 0 →
      ∃ r : ι → ℝ, M *ᵥ r = 0 ∧ δ*‖x-r‖^2 ≤ -(x ⬝ᵥ (M *ᵥ x)) := by
  classical
  let K := LinearMap.ker M.mulVecLin
  obtain ⟨U,comp⟩ := Submodule.exists_isCompl K
  let test (x : ι → ℝ) := x ⬝ᵥ (M *ᵥ h)
  let q (x : ι → ℝ) := -(x ⬝ᵥ (M *ᵥ x))
  let S := (Metric.sphere (0 : ι → ℝ) 1 ∩ (U : Set _)) ∩ {x | test x = 0}
  have ct : Continuous test := continuous_id.dotProduct continuous_const
  have cq : Continuous q := (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).neg
  have compact : IsCompact S := ((isCompact_sphere _ _).inter_right U.closed_of_finiteDimensional).inter_right
    (isClosed_eq ct continuous_const)
  have good {x} (hx : x ∈ S) : 0 < q x := by
    have non := rigid x hx.2
    apply lt_of_le_of_ne (neg_nonneg.mpr non.1)
    intro eq
    have ker : x ∈ K := non.2 (by linarith only [eq])
    have zero := Submodule.disjoint_def.mp comp.disjoint x ker hx.1.2
    have unit := mem_sphere_zero_iff_norm.mp hx.1.1
    simp [zero] at unit
  have gap : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, δ ≤ q x := by
    by_cases some : S.Nonempty
    · obtain ⟨v,hv,minimal⟩ := compact.exists_isMinOn some cq.continuousOn
      exact ⟨q v,good hv,fun _ hy => minimal hy⟩
    · exact ⟨1,zero_lt_one,fun x hx => (some ⟨x,hx⟩).elim⟩
  obtain ⟨δ,pos,lower⟩ := gap
  refine ⟨δ,pos,fun x hx => ?_⟩
  obtain ⟨r,b,hr,hb,repr⟩ := Submodule.codisjoint_iff_exists_add_eq.mp comp.codisjoint x
  have null : M *ᵥ r = 0 := hr
  have annih (v : ι → ℝ) : r ⬝ᵥ (M *ᵥ v) = 0 := by
    simpa only [sym.eq,null,dotProduct_zero] using dotProduct_transpose_mulVec M r v
  subst x
  have prim : test b = 0 := by
    simpa only [add_dotProduct,annih,zero_add] using hx
  refine ⟨r,null,?_⟩
  simp only [add_sub_cancel_left,mulVec_add,null,zero_add,add_dotProduct,annih]
  by_cases zero : b = 0
  · simp [zero]
  have normPos := norm_pos_iff.mpr zero
  let s := ‖b‖⁻¹
  have unit : ‖s • b‖ = 1 := by
    simp only [s,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr normPos),inv_mul_cancel₀ normPos.ne']
  have small := lower (s • b) ⟨⟨mem_sphere_zero_iff_norm.mpr unit,U.smul_mem s hb⟩,by
    change (s • b) ⬝ᵥ (M *ᵥ h) = 0
    rw [smul_dotProduct,show b ⬝ᵥ (M *ᵥ h) = 0 from prim,smul_zero]⟩
  have scale : q (s • b) = s^2 * q b := by
    simp only [q,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring
  rw [scale] at small
  have product := mul_le_mul_of_nonneg_right small (sq_nonneg ‖b‖)
  calc δ*‖b‖^2 ≤ s^2*q b*‖b‖^2 := product
       _ = q b := by dsimp only [s]; field_simp

end AFEquality
