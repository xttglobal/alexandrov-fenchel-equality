/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.DeletionMatrix
import Mathlib.Algebra.QuadraticDiscriminant

/-! The cost of centering a signed height vector at a fixed coarse body. -/

noncomputable section
namespace AFEquality
open Matrix
open scoped Matrix
variable {ι : Type*} [Fintype ι]

/-- For two positive directions whose squared mixed pairing is at most
sixteen times the product of their squared lengths, centering at the
second direction costs a factor of at most sixteen in the action. -/
theorem primitive_centering_estimate (M : Matrix ι ι ℝ) (sym : M.IsSymm)
    (R H : ι → ℝ) (rpos : 0 < R ⬝ᵥ (M *ᵥ R)) (hpos : 0 < H ⬝ᵥ (M *ᵥ H))
    (compare : (H ⬝ᵥ (M *ᵥ R))^2 ≤ 16*(H ⬝ᵥ (M *ᵥ H))*(R ⬝ᵥ (M *ᵥ R)))
    (nonpos : ∀ v : ι → ℝ, v ⬝ᵥ (M *ᵥ R) = 0 → v ⬝ᵥ (M *ᵥ v) ≤ 0)
    (y : ι → ℝ) (primitive : y ⬝ᵥ (M *ᵥ R) = 0) :
    ∃ a : ℝ, (y-a • H) ⬝ᵥ (M *ᵥ H) = 0 ∧
      a^2*(H ⬝ᵥ (M *ᵥ H)) ≤ 15*(-(y ⬝ᵥ (M *ᵥ y))) ∧
      -((y-a • H) ⬝ᵥ (M *ᵥ (y-a • H))) ≤ 16*(-(y ⬝ᵥ (M *ᵥ y))) := by
  let B (x z : ι → ℝ) := x ⬝ᵥ (M *ᵥ z)
  have swap (x z) : B x z = B z x := by
    simpa only [B,sym.eq] using dotProduct_transpose_mulVec M x z
  have rne : B R R ≠ 0 := rpos.ne'
  have hne : B H H ≠ 0 := hpos.ne'
  let b := B H R / B R R
  let u := H-b • R
  have br : b*B R R = B H R := div_mul_cancel₀ _ rne
  have ur : B u R = 0 := by
    change (H-b • R) ⬝ᵥ (M *ᵥ R) = 0
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,br,sub_self]
  have yu : B y u = B y H := by simp [B,u,mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,primitive]
  have uu : B u u * B R R = B H H * B R R - (B H R)^2 := by
    have v : B u u = B H H - 2*b*B H R+b^2*B R R := by
      dsimp only [B,u]
      rw [mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,dotProduct_sub,smul_dotProduct,
        smul_dotProduct,dotProduct_smul,dotProduct_smul]
      simp only [smul_eq_mul]
      rw [show R ⬝ᵥ (M *ᵥ H) = H ⬝ᵥ (M *ᵥ R) from swap R H]
      ring
    rw [v]
    dsimp only [b]
    field_simp [rne]
    <;> ring
  have neg (t : ℝ) : B u u*(t*t)+(2*B y H)*t+B y y ≤ 0 := by
    have orth : B (t • u+y) R = 0 := by
      simp only [B,add_dotProduct,smul_dotProduct,show u ⬝ᵥ (M *ᵥ R) = 0 from ur,smul_zero,primitive,add_zero]
    have h := nonpos _ orth
    simp only [mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
      smul_eq_mul] at h
    change t*(t*B u u+B y u)+(t*B u y+B y y) ≤ 0 at h
    rw [swap u y,yu] at h
    linarith only [h]
  have discr := discrim_le_zero_of_nonpos neg
  unfold discrim at discr
  have square : (B y H)^2 ≤ B u u*B y y := by nlinarith only [discr]
  have mult := mul_le_mul_of_nonneg_right square rpos.le
  have yy : 0 ≤ -B y y := neg_nonneg.mpr (nonpos y primitive)
  have bounded : (B y H)^2 ≤ 15*(-B y y)*(B H H) := by
    apply (mul_le_mul_iff_left₀ (show 0 < B R R from rpos)).mp
    calc
      _ ≤ (B u u*B R R)*B y y := by linarith only [mult]
      _ = ((B H R)^2 - B H H*B R R)*(-B y y) := by rw [uu]; ring
      _ ≤ (15*B H H*B R R)*(-B y y) :=
        mul_le_mul_of_nonneg_right (by linarith only [compare]) yy
      _ = _ := by ring
  let a := B y H / B H H
  have ah : a*B H H = B y H := div_mul_cancel₀ _ hne
  have small : a^2*B H H ≤ 15*(-B y y) := by
    apply (mul_le_mul_iff_left₀ (show 0 < B H H from hpos)).mp
    calc _ = (B y H)^2 := by rw [←ah]; ring
         _ ≤ _ := bounded
  refine ⟨a,?_,small,?_⟩
  · rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,ah,sub_self]
  · simp only [mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    change -(B y y-a*B H y-a*(B y H-a*B H H)) ≤ 16*(-B y y)
    rw [swap H y,←ah]
    linarith only [small]

end AFEquality
