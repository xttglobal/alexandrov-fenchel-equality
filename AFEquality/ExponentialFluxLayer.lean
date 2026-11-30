/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FluxEnergyInequality
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Exponential testing controls the energy of a thin contact layer at order δ². -/

noncomputable section
namespace AFEquality
open MeasureTheory Set
variable {X : Type*} [MeasurableSpace X]

def fluxWeight (δ t : ℝ) := Real.exp (-t/δ)

theorem fluxWeight_pos (δ t : ℝ) : 0 < fluxWeight δ t := Real.exp_pos _

theorem fluxWeight_lower {δ t : ℝ} (pos : 0 < δ) (le : t ≤ δ) :
    Real.exp (-1) ≤ fluxWeight δ t := by
  apply Real.exp_le_exp.mpr
  apply (le_div_iff₀ pos).mpr
  linarith

theorem fluxWeight_upper {δ t : ℝ} (pos : 0 < δ) (le : -δ ≤ t) :
    fluxWeight δ t ≤ Real.exp 1 := by
  apply Real.exp_le_exp.mpr
  apply (div_le_iff₀ pos).mpr
  linarith

/-- A scalar integral estimate after testing with exp(-w/δ): q is the nonnegative
quadratic gradient energy, h and k the two nonnegative contracted Hessians,
and E is the signed integral obtained from the cutoff's second derivative. -/
theorem exponential_layer_energy (μ : Measure X) {δ : ℝ} (pos : 0 < δ)
    (w θ q h k : X → ℝ) (E : ℝ) (wmeas : Measurable w)
    (hθ : ∀ x, 0 ≤ θ x) (hq : ∀ᵐ x ∂μ, 0 ≤ q x) (hh : ∀ᵐ x ∂μ, 0 ≤ h x) (hk : ∀ᵐ x ∂μ, 0 ≤ k x)
    (lower : ∀ x, θ x ≠ 0 → -δ ≤ w x)
    (iq : Integrable (fun x => θ x*q x) μ) (ih : Integrable (fun x => θ x*h x) μ)
    (iwq : Integrable (fun x => θ x*fluxWeight δ (w x)*q x) μ)
    (iwh : Integrable (fun x => θ x*fluxWeight δ (w x)*h x) μ)
    (identity : δ^2*E = (∫ x, θ x*fluxWeight δ (w x)*q x ∂μ)
      -δ*(∫ x, θ x*fluxWeight δ (w x)*h x ∂μ) +δ*(∫ x, θ x*fluxWeight δ (w x)*k x ∂μ)) :
    Real.exp (-1)*(∫ x in {x | w x ≤ δ}, θ x*q x ∂μ) ≤
      δ^2*E + δ*Real.exp 1*(∫ x, θ x*h x ∂μ) := by
  let D := {x | w x ≤ δ}
  have ms : MeasurableSet D := measurableSet_le wmeas measurable_const
  have qbound : Real.exp (-1)*(∫ x in D, θ x*q x ∂μ) ≤ ∫ x, θ x*fluxWeight δ (w x)*q x ∂μ := by
    rw [← integral_indicator ms,← integral_const_mul]
    apply integral_mono_ae ((iq.indicator ms).const_mul _) iwq
    filter_upwards [hq] with x qpos
    by_cases mem : x ∈ D
    · rw [indicator_of_mem mem]
      have le := mul_le_mul_of_nonneg_right (fluxWeight_lower pos mem) (mul_nonneg (hθ x) qpos)
      linarith only [le]
    · rw [indicator_of_notMem mem,mul_zero]
      exact mul_nonneg (mul_nonneg (hθ x) (fluxWeight_pos _ _).le) qpos
  have hbound : (∫ x, θ x*fluxWeight δ (w x)*h x ∂μ) ≤ Real.exp 1*(∫ x, θ x*h x ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae iwh (ih.const_mul _)
    filter_upwards [hh] with x hpos
    by_cases z : θ x=0
    · simp [z]
    · have le := mul_le_mul_of_nonneg_right (fluxWeight_upper pos (lower x z)) (mul_nonneg (hθ x) hpos)
      linarith only [le]
  have kpos : 0 ≤ ∫ x, θ x*fluxWeight δ (w x)*k x ∂μ := integral_nonneg_of_ae (hk.mono fun x p => mul_nonneg (mul_nonneg (hθ x) (fluxWeight_pos _ _).le) p)
  nlinarith only [qbound,identity,mul_le_mul_of_nonneg_left hbound pos.le,mul_nonneg pos.le kpos]

end AFEquality
