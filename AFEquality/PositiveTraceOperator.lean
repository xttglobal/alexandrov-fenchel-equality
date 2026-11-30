/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.TraceOperator
import AFEquality.ConvexChartRegularization
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Positivity and integration of the trace-density representative of a smooth convex slot, including convergence to the original rough mixed mass. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set MeasureTheory Filter
open scoped Topology ContDiff
variable {m : ℕ} (W : MixedChartWindow (m+1)) (i : Fin (m+2)) (B : Fin m → W.Entry)

theorem smooth_trace_nonnegative (g : W.Entry) (smooth : ContDiff ℝ 2 g.val) {K : Set (Space (m+1))}
    (hc : IsCompact K) (inc : K ⊆ interior W.region) :
    0 ≤ᵐ[(W.traceMass i B).restrict K] W.traceOperator i B (actualHessian g.val) := by
  apply ae_nonneg_of_forall_setIntegral_nonneg
  · exact ((W.traceOperator_bounded i B (actualHessian_continuous smooth)).integrable _).integrableOn
  · intro D ms _
    rw [Measure.restrict_restrict ms,← W.smooth_mixed_mass_density i B g smooth hc inc (ms.inter hc.measurableSet) inter_subset_right]
    exact measureReal_nonneg

theorem smooth_trace_test (g : W.Entry) (smooth : ContDiff ℝ 2 g.val) (v : Space (m+1) → ℝ) (vb : BoundedBorel v)
    {K : Set (Space (m+1))} (hc : IsCompact K) (inc : K ⊆ interior W.region) :
    (∫ x in K, v x ∂W.mass i (Fin.cons g B)) =
      ∫ x in K, v x * W.traceOperator i B (actualHessian g.val) x ∂W.traceMass i B := by
  let μ := W.mass i (Fin.cons g B)
  let τ := W.traceMass i B
  let h := W.traceOperator i B (actualHessian g.val)
  have mb := hc.measurableSet
  have hb := W.traceOperator_bounded i B (actualHessian_continuous smooth)
  have eq : μ.toSignedMeasure.restrict K = (τ.withDensityᵥ h).restrict K := by
    ext D ms
    rw [VectorMeasure.restrict_apply _ mb ms,VectorMeasure.restrict_apply _ mb ms,
      Measure.toSignedMeasure_apply_measurable (ms.inter mb),withDensityᵥ_apply (hb.integrable τ) (ms.inter mb)]
    exact W.smooth_mixed_mass_density i B g smooth hc inc (ms.inter mb) inter_subset_right
  change (∫ x in K, v x ∂μ) = ∫ x in K, v x*h x ∂τ
  rw [← integral_indicator mb,← scalar_signed_integral,VectorMeasure.integral_indicator mb]
  change (∫ᵛ x, v x ∂•(μ.toSignedMeasure.restrict K)) = _
  rw [eq,←VectorMeasure.integral_indicator mb,scalar_density_positive τ h _ hb (vb.indicator mb),← integral_indicator mb]
  apply integral_congr_ae
  filter_upwards with x
  by_cases mem : x∈K <;> simp [indicator_apply,mem]

/-- Smooth convex approximants to a zero rough mixed mass have vanishing total Hessian density against every compact smooth cutoff. -/
theorem smooth_density_tendsto_zero (f : W.Entry) (G : ℕ → W.Entry)
    (smooth : ∀ j, ContDiff ℝ 2 (G j).val) (t : TendstoLocallyUniformlyOn (fun j => (G j).val) f.val atTop W.domain)
    (v : Space (m+1) → ℝ) (cont : Continuous v) (hc : HasCompactSupport v) (inc : tsupport v ⊆ interior W.region)
    (zero : W.mass i (Fin.cons f B) (tsupport v) = 0) :
    Tendsto (fun j => ∫ x, v x*W.traceOperator i B (actualHessian (G j).val) x ∂W.traceMass i B)
      atTop (𝓝 0) := by
  have eq : (tsupport v).indicator v = v := by
    funext x
    by_cases mem : x∈tsupport v
    · exact indicator_of_mem mem _
    · rw [indicator_of_notMem mem,image_eq_zero_of_notMem_tsupport mem]
  have vb : BoundedBorel v := eq ▸ BoundedBorel.compact_indicator hc cont
  have value (j) := W.smooth_trace_test i B (G j) (smooth j) v vb hc inc
  have R (x) (n) (out : x ∉ tsupport v) : v x*W.traceOperator i B (actualHessian (G n).val) x=0 := by rw [image_eq_zero_of_notMem_tsupport out,zero_mul]
  have L (x) (out : x ∉ tsupport v) : v x=0 := image_eq_zero_of_notMem_tsupport out
  have ev (j) : (∫ x, v x ∂W.mass i (Fin.cons (G j) B)) = ∫ x, v x*W.traceOperator i B (actualHessian (G j).val) x ∂W.traceMass i B := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero L,← setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => R x j hx)]
    exact value j
  have tend := W.tendsto_mass_integral_of_locallyUniform i (fun j => Fin.cons (G j) B) (Fin.cons f B) (fun a => Fin.cases t (fun b => by
    apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro ε pos x _
    exact ⟨univ,Filter.univ_mem,Filter.Eventually.of_forall fun _ _ _ => by simpa using pos⟩) a) v cont inc
  have limit : (∫ x, v x ∂W.mass i (Fin.cons f B)) = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero L,Measure.restrict_eq_zero.mpr zero,integral_zero_measure]
  simpa only [ev,limit] using tend

end AFEquality.Extrusion.MixedChartWindow
