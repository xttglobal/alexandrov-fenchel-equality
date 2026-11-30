/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.LocalMixedMeasure
import AFEquality.ChartCapGeometry

/-! The canonical finite mixed Monge–Ampère measure on a relatively compact chart. -/

noncomputable section
namespace AFEquality.Extrusion
open Set MeasureTheory Function
open scoped NNReal ENNReal
variable {n m : ℕ}

theorem measurableEmbedding_gnomonic (i : Fin (n+1)) : MeasurableEmbedding (gnomonic i) :=
  (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_gnomonic i)
    (Function.LeftInverse.injective (chartInverse_gnomonic i)) (isOpenMap_gnomonic i)).measurableEmbedding

/-- The chart measure as a measure on Euclidean coordinates. -/
def bodyChartMeasure (i : Fin (m+2)) (C : Fin (m+1) → Body (m+2)) : Measure (Space (m+1)) :=
  ((chartWeightedMeasure i (mixedAreaMeasure C)).toMeasure).comap (gnomonic i)

instance (i : Fin (m+2)) (C : Fin (m+1) → Body (m+2)) : IsFiniteMeasure (bodyChartMeasure i C) := by
  unfold bodyChartMeasure; infer_instance

theorem bodyChartMeasure_open (i : Fin (m+2)) (C : Fin (m+1) → Body (m+2)) {U : Set (Space (m+1))}
    (hU : IsOpen U) : (bodyChartMeasure i C).real U = mixedMongeAmpereMass univ U (fun j => chartFunction i (C j)) := by
  rw [mixed_chart_measure_open i C hU]
  exact congrArg ENNReal.toReal ((measurableEmbedding_gnomonic i).comap_apply _ U)

/-- Compact localization data for representing finite convex functions by support functions. -/
structure MixedChartWindow (n : ℕ) where
  domain : Set (Space n)
  isOpen : IsOpen domain
  convex : Convex ℝ domain
  region : Set (Space n)
  compact : IsCompact region
  nonempty : region.Nonempty
  subset : region ⊆ domain

namespace MixedChartWindow
variable (W : MixedChartWindow (m+1)) (i : Fin (m+2))

abbrev Entry := {f : Space (m+1) → ℝ // ConvexOn ℝ W.domain f}

def representative (f : W.Entry) : Body (m+2) :=
  (exists_body_chart_eqOn i W.isOpen W.compact W.subset f.property W.nonempty).choose

theorem representative_eq (f : W.Entry) : EqOn (chartFunction i (W.representative i f)) f.val W.region :=
  (exists_body_chart_eqOn i W.isOpen W.compact W.subset f.property W.nonempty).choose_spec.2

/-- The local mixed measure, extended by zero outside the window's interior. -/
def mass (F : Fin (m+1) → W.Entry) : Measure (Space (m+1)) :=
  (bodyChartMeasure i (W.representative i ∘ F)).restrict (interior W.region)

instance (F : Fin (m+1) → W.Entry) : IsFiniteMeasure (W.mass i F) := by unfold mass; infer_instance

private theorem mass_from_bodies (F : Fin (m+1) → W.Entry) (C : Fin (m+1) → Body (m+2))
    (rep : ∀ j, EqOn (chartFunction i (C j)) (F j).val W.region) {U : Set (Space (m+1))} (hU : IsOpen U) :
    ((bodyChartMeasure i C).restrict (interior W.region)).real U =
      mixedMongeAmpereMass W.domain (U ∩ interior W.region) (fun j => (F j).val) := by
  rw [measureReal_restrict_apply hU.measurableSet,bodyChartMeasure_open _ _ (hU.inter isOpen_interior)]
  apply mixedMass_eq_of_agree_near isOpen_univ W.isOpen isOpen_interior (subset_univ _)
    (interior_subset.trans W.subset) inter_subset_right _ _ (fun j => convexOn_chartFunction i (C j))
    (fun j => (F j).property) convex_univ W.convex (fun j => (rep j).mono interior_subset)

theorem mass_open (F : Fin (m+1) → W.Entry) {U : Set (Space (m+1))} (hU : IsOpen U) :
    (W.mass i F).real U = mixedMongeAmpereMass W.domain (U ∩ interior W.region) (fun j => (F j).val) :=
  W.mass_from_bodies i F _ (fun j => W.representative_eq i (F j)) hU

theorem mass_eq_restrict_of_representation (F : Fin (m+1) → W.Entry) (C : Fin (m+1) → Body (m+2))
    (rep : ∀ j, EqOn (chartFunction i (C j)) (F j).val W.region) :
    W.mass i F = (bodyChartMeasure i C).restrict (interior W.region) := by
  have eq (U : Set (Space (m+1))) (hU : IsOpen U) :
      W.mass i F U = (bodyChartMeasure i C).restrict (interior W.region) U :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      ((W.mass_open i F hU).trans (W.mass_from_bodies i F C rep hU).symm)
  exact ext_of_generate_finite _ BorelSpace.measurable_eq isPiSystem_isOpen eq (eq _ isOpen_univ)

end MixedChartWindow
end AFEquality.Extrusion
