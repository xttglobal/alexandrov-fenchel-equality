/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallEdgeTensor
import AFEquality.WallEdgeTrace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-! The two limits of the special normal test. -/

noncomputable section
namespace AFEquality.WallEdge
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

/-- The mixed term on the open half-plane tends to zero, including when
the unrestricted signed measure charges the dividing line. -/
theorem mixed_strip_vanishes {X : Type*} [MeasurableSpace X] (μ : SignedMeasure X)
    (s t : X → ℝ) (ms : Measurable s) (mt : Measurable t)
    {a χ : ℝ → ℝ} (ca : Continuous a) (sa : HasCompactSupport a)
    (cc : Continuous χ) (sc : HasCompactSupport χ) :
    Tendsto (fun r : ℝ => ∫ᵛ x in {x | 0 < t x}, a (s x) * χ (t x/r) ∂•μ)
      (𝓝[>] 0) (𝓝 0) := by
  let H := {x | 0 < t x}
  have mH : MeasurableSet H := measurableSet_lt measurable_const mt
  letI := variation_finite (μ.restrict H)
  obtain ⟨A,hA⟩ := sa.exists_bound_of_continuous ca
  obtain ⟨B,hB⟩ := sc.exists_bound_of_continuous cc
  have limχ : Tendsto χ atTop (𝓝 0) :=
    ((hasCompactSupport_iff_eventuallyEq.mp sc).filter_mono
      (by rw [Filter.coclosedCompact_eq_cocompact]; exact atTop_le_cocompact)).tendsto
  have lim := VectorMeasure.tendsto_integral_filter_of_norm_le_const
    (μ := μ.restrict H) (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (f := fun _ => (0:ℝ)) (l := 𝓝[>] 0)
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, AEStronglyMeasurable (fun x => a (s x)*χ (t x/r)) (μ.restrict H).variation from
      Eventually.of_forall fun r =>
      ((ca.measurable.comp ms).mul (cc.measurable.comp (mt.div_const r))).aestronglyMeasurable)
    (show ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᵐ x ∂(μ.restrict H).variation,
        ‖a (s x)*χ (t x/r)‖ ≤ C from
      ⟨A*B,Eventually.of_forall fun r => ae_of_all _ fun x => by
        rw [norm_mul]; exact mul_le_mul (hA _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hA 0))⟩)
    (by
      rw [VectorMeasure.variation_restrict mH]
      filter_upwards [ae_restrict_mem mH] with x hx
      have div : Tendsto (fun r : ℝ => t x / r) (𝓝[>] 0) atTop := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := t x)).pos_mul_atTop hx tendsto_inv_nhdsGT_zero
      simpa using (limχ.comp div).const_mul (a (s x)))
  simpa [H] using lim

/-- The rescaled right derivative of the cutoff tends to minus the trace. -/
theorem normal_kernel_limit {χ m : ℝ → ℝ} (smooth : ContDiff ℝ 1 χ)
    (compact : HasCompactSupport χ) (one : χ 0 = 1) (cm : Continuous m) :
    Tendsto (fun r : ℝ => ∫ t in Ioi 0, deriv χ t * m (r*t)) (𝓝 0) (𝓝 (-m 0)) := by
  let K := tsupport (deriv χ) ∩ Ici 0
  have hk : IsCompact K := compact.deriv.inter_right isClosed_Ici
  have ci := continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun (r t : ℝ) => deriv χ t*m (r*t))
    (((smooth.continuous_deriv le_rfl).comp continuous_snd).mul
      (cm.comp (continuous_fst.mul continuous_snd))) hk
  have eq (r : ℝ) : (∫ t in K, deriv χ t*m (r*t)) = (∫ t in Ioi 0, deriv χ t*m (r*t)) := by
    rw [← integral_Ici_eq_integral_Ioi]
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici inter_subset_right
    intro t ht
    have out : t ∉ tsupport (deriv χ) := fun h => ht.2 ⟨h,ht.1⟩
    simp [image_eq_zero_of_notMem_tsupport out]
  have at0 := ci.tendsto 0
  simp_rw [eq] at at0
  simpa [integral_mul_const,compact.integral_Ioi_deriv_eq smooth,one] using at0

/-- Equality of the mixed term and the normal slice integral forces the
weak second derivative paired against the tangential test to vanish. -/
theorem slice_pairing_zero {X : Type*} [MeasurableSpace X] (μ : SignedMeasure X)
    (s t : X → ℝ) (ms : Measurable s) (mt : Measurable t)
    {a χ m : ℝ → ℝ} (ca : Continuous a) (sa : HasCompactSupport a)
    (smooth : ContDiff ℝ 1 χ) (sc : HasCompactSupport χ) (one : χ 0 = 1)
    (cm : Continuous m)
    (balance : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∫ᵛ x in {x | 0 < t x}, a (s x)*χ (t x/r) ∂•μ) =
        ∫ τ in Ioi 0, deriv χ τ*m (r*τ)) : m 0 = 0 := by
  have z := tendsto_nhds_unique_of_eventuallyEq
    (mixed_strip_vanishes μ s t ms mt ca sa smooth.continuous sc)
    ((normal_kernel_limit smooth sc one cm).mono_left nhdsWithin_le_nhds) balance
  linarith

end AFEquality.WallEdge
