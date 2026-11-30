/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SmoothChartTests
import AFEquality.WeakChartLocality
import AFEquality.ChartMixedOperator
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-! Weak symmetry for the canonical mixed Monge–Ampère measure of arbitrary finite convex chart functions and smooth compactly supported tests. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set MeasureTheory
variable {m : ℕ} (W : MixedChartWindow (m+1)) (i : Fin (m+2)) (B : Fin m → W.Entry)

private theorem real_signed_integral {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (u : X → ℝ) :
    (∫ᵛ x, u x ∂•μ.toSignedMeasure) = ∫ x, u x ∂μ := by
  have e : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) =
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip := by
    ext a b; exact mul_comm _ _
  exact (congrArg (μ.toSignedMeasure.integral u) e).trans VectorMeasure.integral_toSignedMeasure

/-- This identity is local in the fixed convex entries B and in g. The left integral is
an ordinary integral of the test against the positive canonical mass. The signed
measure on the right is the mixed operator applied to the smooth test. -/
theorem compact_test_reciprocity (g : W.Entry) (f : W.dcSpace) (smooth : ContDiff ℝ 2 f.val)
    (hc : HasCompactSupport f.val) (sub : tsupport f.val ⊆ interior W.region) :
    (∫ x, f.val x ∂W.mass i (Fin.cons g B)) =
      ∫ᵛ x, (tsupport f.val).indicator g.val x ∂•(W.mixedOperator i B f) := by
  let K := tsupport f.val
  have ms : MeasurableSet K := (isClosed_tsupport _).measurableSet
  let C := W.representative i ∘ B
  let μ (L : Body (m+2)) := bodyChartMeasure i (Fin.cons L C)
  obtain ⟨P,Q,test,off⟩ := smooth_chart_realization i f.val smooth hc
  obtain ⟨U,V,up,vq,supp⟩ := compactly_mask_chart i (W.representative i g) (W.representative i W.zeroEntry) W.compact
  have certU : EqOn (chartFunction i U) g.val W.region := up.trans (W.representative_eq i g)
  have certV : EqOn (chartFunction i V) W.zeroEntry.val W.region := vq.trans (W.representative_eq i W.zeroEntry)
  have mass (L : Body (m+2)) (v : W.Entry) (rep : EqOn (chartFunction i L) v.val W.region) :
      W.mass i (Fin.cons v B) = (μ L).restrict (interior W.region) :=
    W.mass_eq_restrict_of_representation i _ (Fin.cons L C) (Fin.cases rep (fun j => W.representative_eq i (B j)))
  have fzero (x) (h : x ∉ interior W.region) : f.val x = 0 := image_eq_zero_of_notMem_tsupport (fun hx => h (sub hx))
  have testL (L : Body (m+2)) (v : W.Entry) (rep : EqOn (chartFunction i L) v.val W.region) :
      (∫ x, (chartFunction i P x-chartFunction i Q x) ∂μ L) = ∫ x, f.val x ∂W.mass i (Fin.cons v B) := by
    simp_rw [test]
    rw [mass L v rep]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fzero).symm
  have zero : W.mass i (Fin.cons W.zeroEntry B) = 0 := by
    have eq : W.ofEntry W.zeroEntry = 0 := Subtype.ext rfl
    have h := W.mixedOperator_convex i B W.zeroEntry
    rw [eq,map_zero] at h
    ext D ms
    have e := congrArg (fun ν : SignedMeasure (Space (m+1)) => ν D) h.symm
    rw [Measure.toSignedMeasure_apply_measurable ms,_root_.zero_apply] at e
    exact ((ENNReal.toReal_eq_zero_iff _).mp e).resolve_right (measure_ne_top _ _)
  let p : W.Entry := ⟨chartFunction i P,(convexOn_chartFunction i P).subset (subset_univ _) W.convex⟩
  let q : W.Entry := ⟨chartFunction i Q,(convexOn_chartFunction i Q).subset (subset_univ _) W.convex⟩
  have rep := W.mixedOperator_rep i B f p q (funext fun x => (test x).symm)
  have external : (μ P).restrict Kᶜ=(μ Q).restrict Kᶜ := by
    apply bodyChartMeasure_restrict_eq i _ _ (isClosed_tsupport _).isOpen_compl
    intro j
    refine Fin.cases ?_ (fun _ _ _ => rfl) j
    intro x hx
    exact sub_eq_zero.mp ((test x).trans (image_eq_zero_of_notMem_tsupport hx))
  let u := fun x => chartFunction i U x-chartFunction i V x
  have ui (L : Body (m+2)) : Integrable u (μ L) :=
    (chartFunction_integrable i _ U).sub (chartFunction_integrable i _ V)
  have ug : EqOn u g.val K := fun x hx => by
    have incl := interior_subset (sub hx)
    change chartFunction i U x-chartFunction i V x=g.val x
    rw [certU incl,certV incl]; change _-0=_; exact sub_zero _
  have collapse (L : Body (m+2)) (v : W.Entry) (rep : EqOn (chartFunction i L) v.val W.region) :
      (∫ x in K, u x ∂μ L) = ∫ x, K.indicator g.val x ∂W.mass i (Fin.cons v B) := by
    rw [mass L v rep,integral_indicator ms,Measure.restrict_restrict ms,inter_eq_left.mpr sub]
    exact setIntegral_congr_fun ms ug
  have integrable (L : Body (m+2)) (v : W.Entry) (rep : EqOn (chartFunction i L) v.val W.region) :
      (W.mass i (Fin.cons v B)).toSignedMeasure.Integrable (K.indicator g.val) := by
    rw [VectorMeasure.Integrable,Measure.variation_toSignedMeasure,mass L v rep]
    apply IntegrableOn.integrable_indicator _ ms
    rw [IntegrableOn,Measure.restrict_restrict ms,inter_eq_left.mpr sub]
    exact (ui L).integrableOn.congr (Filter.mem_of_superset (ae_restrict_mem ms) ug)
  have sw := chart_mixed_reciprocity i C P Q U V off supp
  rw [testL U g certU,testL V W.zeroEntry certV,zero,integral_zero_measure,sub_zero] at sw
  rw [rep,VectorMeasure.integral_sub_vectorMeasure (integrable P p (fun _ _ => rfl)) (integrable Q q (fun _ _ => rfl)),real_signed_integral,real_signed_integral]
  exact sw.trans ((integral_difference_localizes (μ P) (μ Q) u (ui P) (ui Q) ms external).trans
    (congrArg₂ (·-·) (collapse P p (fun _ _ => rfl)) (collapse Q q (fun _ _ => rfl))))

end AFEquality.Extrusion.MixedChartWindow
