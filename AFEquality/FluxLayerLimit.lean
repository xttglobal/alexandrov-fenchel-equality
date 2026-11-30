/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FluxPlateau
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The trace mass of a shrinking positive gap layer tends to zero; the smooth
cutoff converges to the contact-set flux. -/

noncomputable section
namespace AFEquality
open Set Filter MeasureTheory
open scoped Topology
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

private theorem integral_indicator_one_real (D : Set X) (ms : MeasurableSet D) :
    (∫ x, D.indicator (fun _ => (1:ℝ)) x ∂μ) = μ.real D := by simp [integral_indicator ms]

theorem positive_layer_vanishes (w : X → ℝ) (meas : Measurable w) (δ : ℕ → ℝ) (t : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => μ.real {x | 0<w x ∧ w x≤2*δ n}) atTop (𝓝 0) := by
  let D := fun n => {x | 0<w x ∧ w x≤2*δ n}
  have ms (n) : MeasurableSet (D n) := (measurableSet_lt measurable_const meas).inter (measurableSet_le meas measurable_const)
  have eq (n) := integral_indicator_one_real μ (D n) (ms n)
  have bound (n) (x : X) : ‖(D n).indicator (fun _ => (1:ℝ)) x‖ ≤ 1 := by
    by_cases h : x ∈ D n <;> simp [indicator_apply,h]
  have conv (x : X) : Tendsto (fun n => (D n).indicator (fun _ => (1:ℝ)) x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    by_cases pos : 0<w x
    · have e : Tendsto (fun n => 2*δ n) atTop (𝓝 0) := by simpa using t.const_mul (2:ℝ)
      filter_upwards [(tendsto_order.mp e).2 (w x) pos] with n hn
      exact (indicator_of_notMem (fun h : x ∈ D n => hn.not_ge h.2) _).symm
    · exact Filter.Eventually.of_forall fun n => (indicator_of_notMem (fun h : x ∈ D n => pos h.1) _).symm
  have result := tendsto_integral_of_dominated_convergence (μ:=μ) (fun _ : X => (1:ℝ))
    (fun n => (measurable_const.indicator (ms n)).aestronglyMeasurable) (integrable_const 1)
    (fun n => Filter.Eventually.of_forall (bound n)) (Filter.Eventually.of_forall conv)
  simpa only [eq,integral_zero] using result

theorem cutoff_flux_tendsto (w f : X → ℝ) (meas : Measurable w) (nonneg : ∀ x, 0 ≤ w x)
    (hf : Integrable f μ) (δ : ℕ → ℝ) (pos : ∀ n, 0 < δ n) (t : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, fluxPlateau (w x/δ n)*f x ∂μ) atTop (𝓝 (∫ x in {x | w x=0}, f x ∂μ)) := by
  let Z := {x | w x=0}
  have ms : MeasurableSet Z := measurableSet_eq_fun meas measurable_const
  have lim (x : X) : Tendsto (fun n => fluxPlateau (w x/δ n)*f x) atTop (𝓝 (Z.indicator f x)) := by
    by_cases z : w x=0
    · simp only [z,zero_div,fluxPlateau_one (by norm_num : (0:ℝ) ≤ 1/2),one_mul,indicator_of_mem (show x∈Z from z)]
      exact tendsto_const_nhds
    · have op : 0<w x := lt_of_le_of_ne (nonneg x) (Ne.symm z)
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_order.mp t).2 (w x) op] with n hn
      rw [indicator_of_notMem (show x ∉ Z from z),fluxPlateau_zero ((one_le_div (pos n)).mpr hn.le),zero_mul]
  have ae (n : ℕ) : AEStronglyMeasurable (fun x => fluxPlateau (w x/δ n)*f x) μ :=
    (fluxPlateau_smooth.continuous.measurable.comp (meas.div_const _)).aestronglyMeasurable.mul hf.1
  rw [← integral_indicator ms]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) ae hf.norm _ (Filter.Eventually.of_forall lim)
  intro n
  filter_upwards with x
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (fluxPlateau_range _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (fluxPlateau_range _).2

theorem contact_flux_zero_of_layer_bound (w f : X → ℝ) (meas : Measurable w) (nonneg : ∀ x, 0 ≤ w x)
    (hf : Integrable f μ) (δ : ℕ → ℝ) (pos : ∀ n, 0 < δ n) (t : Tendsto δ atTop (𝓝 0))
    (C : ℝ) (bound : ∀ n,
      (∫ x, fluxPlateau (w x/δ n)*f x ∂μ)^2 ≤ C*μ.real {x | 0<w x ∧ w x≤2*δ n}) :
    (∫ x in {x | w x=0}, f x ∂μ) = 0 := by
  have flux := (cutoff_flux_tendsto μ w f meas nonneg hf δ pos t).pow 2
  have mass := (positive_layer_vanishes μ w meas δ t).const_mul C
  have ee := le_of_tendsto_of_tendsto' flux mass bound
  rw [mul_zero] at ee
  exact sq_eq_zero_iff.mp (le_antisymm ee (sq_nonneg _))

end AFEquality
