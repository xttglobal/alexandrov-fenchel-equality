/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChartIntegration

/-! Locality of a chart mixed measure for arbitrary Borel sets and integrals. -/

noncomputable section
namespace AFEquality.Extrusion
open Set MeasureTheory
variable {m : ℕ}

/-- Chart representatives that agree on an open set give identical restrictions as finite measures. -/
theorem bodyChartMeasure_restrict_eq (i : Fin (m+2)) (C L : Fin (m+1) → Body (m+2))
    {O : Set (Space (m+1))} (op : IsOpen O) (agree : ∀ j, EqOn (chartFunction i (C j)) (chartFunction i (L j)) O) :
    (bodyChartMeasure i C).restrict O = (bodyChartMeasure i L).restrict O := by
  have eq (U : Set (Space (m+1))) (hu : IsOpen U) :
      (bodyChartMeasure i C).restrict O U = (bodyChartMeasure i L).restrict O U := by
    rw [Measure.restrict_apply hu.measurableSet,Measure.restrict_apply hu.measurableSet]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (bodyChartMeasure i C).real _=(bodyChartMeasure i L).real _
    rw [bodyChartMeasure_open i C (hu.inter op),bodyChartMeasure_open i L (hu.inter op)]
    exact mixedMass_eq_of_agree_near isOpen_univ isOpen_univ op (subset_univ _) (subset_univ _)
      inter_subset_right _ _ (fun j => convexOn_chartFunction i (C j)) (fun j => convexOn_chartFunction i (L j))
      convex_univ convex_univ agree
  exact ext_of_generate_finite _ BorelSpace.measurable_eq isPiSystem_isOpen eq (eq univ isOpen_univ)

theorem integral_difference_localizes {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    (f : X → ℝ) (hf : Integrable f μ) (hg : Integrable f ν) {K : Set X}
    (ms : MeasurableSet K) (outside : μ.restrict Kᶜ = ν.restrict Kᶜ) :
    (∫ x, f x ∂μ) - (∫ x, f x ∂ν) = (∫ x in K, f x ∂μ) - (∫ x in K, f x ∂ν) := by
  rw [← integral_add_compl ms hf,← integral_add_compl ms hg]
  change (_ + (∫ x, f x ∂μ.restrict Kᶜ))-(_+(∫ x, f x ∂ν.restrict Kᶜ))=_
  rw [outside]; abel

end AFEquality.Extrusion
