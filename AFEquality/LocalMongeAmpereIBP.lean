/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChartTestReciprocity
import AFEquality.HessianDensity
import AFEquality.ScalarDensityIntegral

/-! Integration by parts for the locally represented mixed Monge–Ampère measure
and the measure-valued mixed Hessian. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set MeasureTheory
variable {m : ℕ} (W : MixedChartWindow (m+1)) (i : Fin (m+2)) (B : Fin m → W.Entry)

private theorem bounded_on_compact (K : Set (Space (m+1))) (hc : IsCompact K) (f : Space (m+1) → ℝ) (h : Continuous f) :
    BoundedBorel (K.indicator f) := by
  obtain ⟨c,b⟩ := hc.exists_bound_of_continuousOn h.continuousOn
  refine ⟨h.measurable.indicator hc.measurableSet,max 0 c,fun x => ?_⟩
  by_cases mem : x ∈ K
  · rw [indicator_of_mem mem]; exact (b x mem).trans (le_max_right _ _)
  · rw [indicator_of_notMem mem,norm_zero]; exact le_max_left _ _

/-- Local integration by parts, including the three-dimensional case.
The first slot g and every entry of B may be arbitrary finite convex functions on the chart domain. -/
theorem mixed_monge_ampere_integration_by_parts (g : W.Entry) (ζ : Space (m+1) → ℝ)
    (smooth : ContDiff ℝ 2 ζ) (hc : HasCompactSupport ζ) (sub : tsupport ζ ⊆ interior W.region) :
    (∫ x, ζ x ∂W.mass i (Fin.cons g B)) =
      ∑ a : Fin (m+1), ∑ b : Fin (m+1),
        ∫ᵛ x, g.val x * component (actualHessian ζ) a b x ∂•(W.coefficient i B a b) := by
  let K := tsupport ζ
  let A := actualHessian ζ
  have ms : MeasurableSet K := (isClosed_tsupport _).measurableSet
  obtain ⟨p,q,cvp,cvq,diff⟩ := compact_smooth_dc ζ smooth hc
  let f : W.dcSpace := ⟨ζ,⟨p,cvp.subset (subset_univ _) W.convex⟩,⟨q,cvq.subset (subset_univ _) W.convex⟩,diff⟩
  let u := K.indicator g.val
  have changeMeasure : (W.mixedOperator i B f).restrict K = (W.hessianDensity i B A).restrict K := by
    ext D hD
    rw [VectorMeasure.restrict_apply _ ms hD,VectorMeasure.restrict_apply _ ms hD]
    exact W.mixedOperator_eq_hessianDensity_on i B f smooth hc sub (hD.inter ms) inter_subset_right
  have gbd : BoundedBorel u := by
    have rep : u = K.indicator (chartFunction i (W.representative i g)) := by
      apply Set.indicator_congr
      intro x hx
      exact (W.representative_eq i g (interior_subset (sub hx))).symm
    rw [rep]
    exact bounded_on_compact K hc _ (continuousOn_univ.mp ((convexOn_chartFunction i _).continuousOn isOpen_univ))
  have hbd (a b) : BoundedBorel (W.boundedComponent A a b) :=
    bounded_on_compact _ W.compact _ (component_continuous (actualHessian_continuous smooth) a b)
  have allint (ν : SignedMeasure (Space (m+1))) : ν.Integrable u := by
    letI := signed_variation_finite ν
    exact gbd.signedIntegrable _
  have co (a b : Fin (m+1)) (x : Space (m+1)) :
      u x*W.boundedComponent A a b x = g.val x*component A a b x := by
    by_cases inK : x ∈ K
    · simp only [u,boundedComponent,indicator_of_mem inK,indicator_of_mem (interior_subset (sub inK))]
    · have outside : x ∉ tsupport (fderiv ℝ ζ) := fun hx => inK (tsupport_fderiv_subset ℝ hx)
      have zero : A x=0 := fderiv_of_notMem_tsupport ℝ outside
      simp only [u,indicator_of_notMem inK,zero_mul,component,zero,ContinuousLinearMap.zero_apply,mul_zero]
  calc
    _ = ∫ᵛ x, u x ∂•(W.mixedOperator i B f) := W.compact_test_reciprocity i B g f smooth hc sub
    _ = ∫ᵛ x, u x ∂•(W.hessianDensity i B A) := by
      change (∫ᵛ x, K.indicator g.val x ∂•(W.mixedOperator i B f)) = ∫ᵛ x, K.indicator g.val x ∂•(W.hessianDensity i B A)
      rw [VectorMeasure.integral_indicator ms,VectorMeasure.integral_indicator ms]
      exact congrArg (fun ν : SignedMeasure (Space (m+1)) => ∫ᵛ x, g.val x ∂•ν) changeMeasure
    _ = _ := by
      simp only [hessianDensity,VectorMeasure.integral_finsetSum_vectorMeasure (fun _ _ => allint _)]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [weightedCoefficient,scalar_density_integral _ _ _ (hbd a b) gbd]
      simp_rw [co a b]
      rfl

end AFEquality.Extrusion.MixedChartWindow
