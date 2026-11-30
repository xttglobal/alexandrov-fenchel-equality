/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.UpperSupportBodies

/-! Homogeneity of the canonical diagonal area measure. -/

noncomputable section
namespace AFEquality
open MeasureTheory
open scoped NNReal Pointwise
variable {m : ℕ}

theorem diagonal_area_scale (K : Body (m+2)) (t : ℝ≥0) (ht : 0 < t) :
    (mixedAreaMeasure (fun _ : Fin (m+1) => t • K) : Measure (Sphere (m+2))) =
      t^(m+1) • (mixedAreaMeasure (fun _ : Fin (m+1) => K) : Measure (Sphere (m+2))) := by
  let M := fun Q : Body (m+2) => (mixedAreaMeasure (fun _ : Fin (m+1) => Q) : Measure (Sphere (m+2)))
  have bound (Q : Body (m+2)) (s : ℝ≥0) : s^(m+1) • M Q ≤ M (s • Q) := by
    have h := mixedArea_summand_domination (fun C => (mixedAreaMeasure C : Measure _))
      mixedAreaMeasure_represents (fun _ => Q) (fun _ => s • Q) (fun _ => s)
      (fun _ => ⟨0,(add_zero _).symm⟩)
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h
  change M (t • K) = t^(m+1) • M K
  apply le_antisymm _ (bound K t)
  have b := bound (t • K) t⁻¹
  rw [← mul_smul,inv_mul_cancel₀ ht.ne',one_smul] at b
  intro S
  have p := mul_le_mul_right (b S) ((t^(m+1) : ℝ≥0) : ENNReal)
  simp only [Measure.smul_apply,ENNReal.smul_def,smul_eq_mul] at p ⊢
  rwa [← mul_assoc,← ENNReal.coe_mul,← mul_pow,mul_inv_cancel₀ ht.ne',one_pow,ENNReal.coe_one,one_mul] at p

end AFEquality
