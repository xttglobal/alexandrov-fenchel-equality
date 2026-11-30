/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Cauchy–Schwarz for an integrated positive semidefinite matrix field, in the form used on a flux layer. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory

theorem square_le_product_of_positive_pencil (a b c : ℝ) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ a+2*t*b+t^2*c) : b^2 ≤ a*c := by
  rcases hc.eq_or_lt with hz|hp
  · subst c
    by_cases z : b=0
    · simp [z]
    · have p := h (-(a+1)/(2*b))
      have nz : 2*b≠0 := mul_ne_zero (by norm_num) z
      have e : 2 * (-(a+1)/(2*b)) * b = -(a+1) := by
        field_simp <;> ring
      rw [e,mul_zero,add_zero] at p
      linarith
  · have p := mul_nonneg (h (-b/c)) hp.le
    have q : (a+2*(-b/c)*b+(-b/c)^2*c)*c = a*c-b^2 := by
      field_simp <;> ring
    linarith only [p,q]

theorem flux_energy_cauchy_schwarz {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (a b c : X → ℝ) (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (posC : 0 ≤ᵐ[μ] c) (pos : ∀ t : ℝ, ∀ᵐ x ∂μ, 0 ≤ a x+2*t*b x+t^2*c x) :
    (∫ x, b x ∂μ)^2 ≤ (∫ x, a x ∂μ) * (∫ x, c x ∂μ) := by
  apply square_le_product_of_positive_pencil _ _ _ (integral_nonneg_of_ae posC)
  intro t
  have h := integral_nonneg_of_ae (pos t)
  have e := integral_add (μ:=μ) (f:=fun x => a x+2*t*b x) (g:=fun x => t^2*c x) (ha.add (hb.const_mul (2*t))) (hc.const_mul (t^2))
  rw [e,
    integral_add ha (hb.const_mul (2*t)),integral_const_mul,integral_const_mul] at h
  exact h

end AFEquality
