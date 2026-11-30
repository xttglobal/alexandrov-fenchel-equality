/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.EuclideanChartMass
import AFEquality.Sufficiency

/-! Integrals and reciprocity for mixed Monge–Ampère measures in Euclidean charts. -/

noncomputable section
namespace AFEquality.Extrusion
open Set MeasureTheory
open scoped Pointwise NNReal ENNReal
variable {n m : ℕ}

theorem measurable_chartInverse (i : Fin (n+1)) : Measurable (chartInverse i) := by
  change Measurable ((fun u : Sphere (n+1) => (-u.val i)⁻¹) • (fun u : Sphere (n+1) => dropCoordinate i u.val))
  apply Measurable.smul
  · exact (((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).measurable.neg).inv
  · exact ((dropCoordinate i).continuous_of_finiteDimensional.comp continuous_subtype_val).measurable

private theorem continuous_chart_test (i : Fin (m+2)) (P : Body (m+2)) : Continuous (chartFunction i P) :=
  (continuous_h P).comp ((insertZero i).continuous_of_finiteDimensional.sub continuous_const)

private theorem chart_test_weight (i : Fin (m+2)) (P : Body (m+2)) :
    (fun u => chartWeight i u • (range (gnomonic i)).indicator (chartFunction i P ∘ chartInverse i) u) =
      (range (gnomonic i)).indicator (sphereSupport P) := by
  classical
  funext u
  by_cases hu : u ∈ range (gnomonic i)
  · obtain ⟨x,rfl⟩ := hu
    rw [indicator_of_mem (mem_range_self x),indicator_of_mem (mem_range_self x),Function.comp_apply,chartInverse_gnomonic,
      sphereSupport_gnomonic]
    change ((-((gnomonic i x).val i)).toNNReal:ℝ) * _ = _
    rw [gnomonic_coordinate,neg_neg,Real.coe_toNNReal _ (inv_nonneg.mpr (norm_nonneg _))]
  · rw [indicator_of_notMem hu,indicator_of_notMem hu,smul_zero]

theorem chartFunction_integrable (i : Fin (m+2)) (C : Fin (m+1) → Body (m+2)) (P : Body (m+2)) :
    Integrable (chartFunction i P) (bodyChartMeasure i C) := by
  let F := chartFunction i P ∘ chartInverse i
  let U := range (gnomonic i)
  have ms : MeasurableSet U := (measurableEmbedding_gnomonic i).measurableSet_range
  have meas : Measurable F := (continuous_chart_test i P).measurable.comp (measurable_chartInverse i)
  have integr : Integrable F ((bodyChartMeasure i C).map (gnomonic i)) := by
    rw [bodyChartMeasure,(measurableEmbedding_gnomonic i).map_comap]
    change IntegrableOn F U (chartWeightedMeasure i (mixedAreaMeasure C)).toMeasure
    rw [← integrable_indicator_iff ms]
    change Integrable (U.indicator F) ((mixedAreaMeasure C).toMeasure.withDensity _)
    rw [integrable_withDensity_iff_integrable_smul (chartWeight i).continuous.measurable]
    rw [chart_test_weight i P]
    exact ((sphereSupport P).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator ms
  have comp := (integrable_map_measure meas.aestronglyMeasurable (continuous_gnomonic i).aemeasurable).mp integr
  simpa only [F,Function.comp_def,chartInverse_gnomonic] using comp

theorem integral_chartFunction (i : Fin (m+2)) (C : Fin (m+1) → Body (m+2)) (P : Body (m+2)) :
    (∫ x, chartFunction i P x ∂bodyChartMeasure i C) =
      ∫ u in range (gnomonic i), sphereSupport P u ∂(mixedAreaMeasure C).toMeasure := by
  let F := chartFunction i P ∘ chartInverse i
  have ms := (measurableEmbedding_gnomonic i).measurableSet_range
  have meas : Measurable F := (continuous_chart_test i P).measurable.comp (measurable_chartInverse i)
  have inv (x) : F (gnomonic i x) = chartFunction i P x := by simp [F,chartInverse_gnomonic]
  simp_rw [← inv]
  rw [← integral_map (continuous_gnomonic i).aemeasurable meas.aestronglyMeasurable,
    bodyChartMeasure,(measurableEmbedding_gnomonic i).map_comap,← integral_indicator ms]
  change (∫ x, (range (gnomonic i)).indicator F x ∂(mixedAreaMeasure C).toMeasure.withDensity _) = _
  rw [integral_withDensity_eq_integral_smul (chartWeight i).continuous.measurable,← integral_indicator ms]
  exact congrArg (fun g : Sphere (m+2) → ℝ => ∫ z, g z ∂(mixedAreaMeasure C).toMeasure) (chart_test_weight i P)

private theorem compact_chart_pairing (i : Fin (m+2)) (C : Fin (m+1) → Body (m+2)) (P Q : Body (m+2))
    (support : EqOn (sphereSupport P) (sphereSupport Q) (range (gnomonic i))ᶜ) :
    (∫ x, (chartFunction i P x-chartFunction i Q x) ∂bodyChartMeasure i C) =
      (∫ u, sphereSupport P u ∂(mixedAreaMeasure C).toMeasure)-(∫ u, sphereSupport Q u ∂(mixedAreaMeasure C).toMeasure) := by
  have int (K : Body (m+2)) : Integrable (sphereSupport K) (mixedAreaMeasure C).toMeasure :=
    (sphereSupport K).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ms := (measurableEmbedding_gnomonic i).measurableSet_range
  rw [integral_sub (chartFunction_integrable i C P) (chartFunction_integrable i C Q),
    integral_chartFunction,integral_chartFunction,← integral_sub (int P) (int Q),
    ← integral_sub (int P).integrableOn (int Q).integrableOn,← integral_indicator ms]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    by_cases hu : u ∈ range (gnomonic i)
    · rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu]
      exact (sub_eq_zero.mpr (support hu)).symm

/-- Reciprocity localized to the Euclidean chart for two differences which vanish on
its complementary hemisphere. Each integral uses the chart mixed measure. -/
theorem chart_mixed_reciprocity (i : Fin (m+2)) (B : Fin m → Body (m+2)) (P Q U V : Body (m+2))
    (pq : EqOn (sphereSupport P) (sphereSupport Q) (range (gnomonic i))ᶜ)
    (uv : EqOn (sphereSupport U) (sphereSupport V) (range (gnomonic i))ᶜ) :
    (∫ x, (chartFunction i P x-chartFunction i Q x) ∂bodyChartMeasure i (Fin.cons U B)) -
      (∫ x, (chartFunction i P x-chartFunction i Q x) ∂bodyChartMeasure i (Fin.cons V B)) =
    (∫ x, (chartFunction i U x-chartFunction i V x) ∂bodyChartMeasure i (Fin.cons P B)) -
      (∫ x, (chartFunction i U x-chartFunction i V x) ∂bodyChartMeasure i (Fin.cons Q B)) := by
  let μ := fun X : Body (m+2) => (mixedAreaMeasure (Fin.cons X B)).toMeasure
  have sw := area_reciprocity (C:=B) μ (fun X => mixedAreaMeasure_represents (Fin.cons X B))
  rw [compact_chart_pairing i _ P Q pq,compact_chart_pairing i _ P Q pq,
    compact_chart_pairing i _ U V uv,compact_chart_pairing i _ U V uv]
  change (∫ u, sphereSupport P u ∂μ U)-(∫ u, sphereSupport Q u ∂μ U)-
    ((∫ u, sphereSupport P u ∂μ V)-(∫ u, sphereSupport Q u ∂μ V)) = _
  rw [sw P U,sw Q U,sw P V,sw Q V]
  dsimp [μ]; abel

end AFEquality.Extrusion
