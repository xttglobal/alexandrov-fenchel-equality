/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PositiveTraceOperator
import AFEquality.CanonicalTensorDivergence

/-! Green symmetry and first-derivative flux in the common canonical trace measure, with either smooth factor compactly supported in the chart. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set MeasureTheory
variable {m : ℕ} (W : MixedChartWindow (m+1)) (i : Fin (m+2)) (B : Fin m → W.Entry)

abbrev axisDerivative (u : Space (m+1) → ℝ) (a : Fin (m+1)) (x : Space (m+1)) := fderiv ℝ u x (coordinateAxis a)

def rowFlux (u : Space (m+1) → ℝ) (b : Fin (m+1)) (x : Space (m+1)) :=
  ∑ a, axisDerivative u a x * W.clippedDensity i B a b x

def fluxForm (u v : Space (m+1) → ℝ) (x : Space (m+1)) :=
  ∑ a, ∑ b, axisDerivative u a x * axisDerivative v b x * W.clippedDensity i B a b x

private theorem bounded_compact {u : Space (m+1) → ℝ} (cu : Continuous u) (hc : HasCompactSupport u) : BoundedBorel u := by
  have eq : (tsupport u).indicator u=u := by
    funext x; by_cases m : x ∈ tsupport u
    · exact indicator_of_mem m _
    · rw [indicator_of_notMem m,image_eq_zero_of_notMem_tsupport m]
  exact eq ▸ BoundedBorel.compact_indicator hc cu

private theorem partial_cont {u : Space (m+1) → ℝ} (cu : ContDiff ℝ 1 u) (a : Fin (m+1)) :
    Continuous (axisDerivative u a) := ((cu.fderiv_right (m:=0) (by decide)).continuous).clm_apply continuous_const

theorem rowFlux_bounded {u : Space (m+1) → ℝ} (cu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (b : Fin (m+1)) :
    BoundedBorel (W.rowFlux i B u b) :=
  BoundedBorel.sum _ _ fun a _ => (bounded_compact (partial_cont cu a) (hc.fderiv_apply ℝ _)).mul (W.clippedDensity_bounded i B a b)

theorem rowFlux_zero {u : Space (m+1) → ℝ} (cu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (inc : tsupport u ⊆ interior W.region) (b : Fin (m+1)) :
    (∫ x, W.rowFlux i B u b x ∂W.traceMass i B) = 0 := by
  have sw := W.canonical_tensor_divergence i B isOpen_interior Subset.rfl u cu hc inc b
  have bd (a) := bounded_compact (partial_cont cu a) (hc.fderiv_apply ℝ (coordinateAxis a))
  have iq (a : Fin (m+1)) := ((bd a).mul (W.clippedDensity_bounded i B a b)).integrable (W.traceMass i B)
  change (∫ x, ∑ a, axisDerivative u a x*W.clippedDensity i B a b x ∂W.traceMass i B) = 0
  rw [integral_finsetSum _ (fun a _ => iq a)]
  convert sw using 1
  apply Finset.sum_congr rfl
  intro a _
  rw [W.coefficient_integral_trace i B a b _ (bd a)]
  exact integral_congr_ae ((W.clippedDensity_eq i B a b).mono (fun x h => congrArg (axisDerivative u a x * ·) h))

def Localized (u : Space (m+1) → ℝ) := HasCompactSupport u ∧ tsupport u ⊆ interior W.region

theorem fluxForm_symm (u v : Space (m+1) → ℝ) (x : Space (m+1)) :
    W.fluxForm i B u v x = W.fluxForm i B v u x := by
  unfold fluxForm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have symm := congrArg (fun ν : SignedMeasure (Space (m+1)) => max (-1:ℝ) (min (ν.rnDeriv (W.traceMass i B) x) 1))
    (W.mixedHessianTensor_symm i B (coordinateAxis b) (coordinateAxis a))
  change W.clippedDensity i B b a x=W.clippedDensity i B a b x at symm
  rw [symm]; ring

theorem smooth_trace_green (u v : Space (m+1) → ℝ) (cu : ContDiff ℝ 2 u) (cv : ContDiff ℝ 2 v)
    (loc : W.Localized u ∨ W.Localized v) :
    (∫ x, u x*W.traceOperator i B (actualHessian v) x ∂W.traceMass i B) =
      -(∫ x, W.fluxForm i B u v x ∂W.traceMass i B) := by
  let τ := W.traceMass i B
  let T := W.clippedDensity i B
  let G (b : Fin (m+1)) x := u x*axisDerivative v b x
  have pv (b) : ContDiff ℝ 1 (axisDerivative v b) := (cv.fderiv_right (m:=1) (by decide)).clm_apply contDiff_const
  have gu (b) : ContDiff ℝ 1 (G b) := (cu.of_le (by decide)).mul (pv b)
  have gl (b) : W.Localized (G b) := by
    rcases loc with ⟨c,s⟩|⟨c,s⟩
    · exact ⟨c.mul_right,tsupport_mul_subset_left.trans s⟩
    · exact ⟨(c.fderiv_apply ℝ _).mul_left,tsupport_mul_subset_right.trans ((tsupport_fderiv_apply_subset ℝ _).trans s)⟩
  have z (b) := W.rowFlux_zero i B (gu b) (gl b).1 (gl b).2 b
  have ig (b) := (W.rowFlux_bounded i B (gu b) (gl b).1 b).integrable τ
  have equal (x : Space (m+1)) : (∑ b, W.rowFlux i B (G b) b x) =
      u x * W.traceOperator i B (actualHessian v) x + W.fluxForm i B u v x := by
    have s (a b : Fin (m+1)) : axisDerivative (G b) a x = u x * component (actualHessian v) a b x + axisDerivative u a x *axisDerivative v b x := by
      change fderiv ℝ (fun z => u z*axisDerivative v b z) x (coordinateAxis a) = _
      rw [fderiv_fun_mul (cu.differentiable (by decide) x) ((pv b).differentiable (by decide) x)]
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      change u x*fderiv ℝ (fun z => fderiv ℝ v z (coordinateAxis b)) x (coordinateAxis a)+_ = _
      rw [fderiv_direction _ cv]
      change _+axisDerivative v b x*axisDerivative u a x=_; ring
    have remove (a b : Fin (m+1)) : u x*component (actualHessian v) a b x = u x*W.boundedComponent (actualHessian v) a b x := by
      by_cases mem : x ∈ W.region
      · rw [boundedComponent,indicator_of_mem mem]
      · rw [boundedComponent,indicator_of_notMem mem,mul_zero]
        rcases loc with ⟨_,l⟩|⟨_,l⟩
        · rw [image_eq_zero_of_notMem_tsupport (fun hx => mem (interior_subset (l hx)) : x ∉ tsupport u),zero_mul]
        · have out : x ∉ tsupport (fderiv ℝ v) := fun hx => mem (interior_subset (l (tsupport_fderiv_subset ℝ hx)))
          have vz : actualHessian v x = 0 := fderiv_of_notMem_tsupport ℝ out
          simp [component,vz]
    simp only [rowFlux,traceOperator,fluxForm,Finset.mul_sum,← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [s,add_mul,remove]
    ring
  have hpair (a b : Fin (m+1)) : BoundedBorel (fun x => axisDerivative u a x * axisDerivative v b x) := by
    apply bounded_compact ((partial_cont (cu.of_le (by decide)) a).mul (partial_cont (cv.of_le (by decide)) b))
    rcases loc with ⟨c,_⟩|⟨c,_⟩
    · exact (c.fderiv_apply ℝ _).mul_right
    · exact (c.fderiv_apply ℝ _).mul_left
  have integrableFlux : Integrable (W.fluxForm i B u v) τ :=
    (BoundedBorel.sum _ _ (fun a _ => BoundedBorel.sum _ _ (fun b _ => (hpair a b).mul (W.clippedDensity_bounded i B a b)))).integrable τ
  have integralSum : Integrable (fun x => ∑ b, W.rowFlux i B (G b) b x) τ := integrable_finsetSum _ (fun b _ => ig b)
  have ih : Integrable (fun x => u x*W.traceOperator i B (actualHessian v) x) τ :=
    (integralSum.sub integrableFlux).congr (Filter.Eventually.of_forall fun x => by simpa [equal] using (add_sub_cancel_right (u x*W.traceOperator i B (actualHessian v) x) (W.fluxForm i B u v x)))
  have vanish : (∫ x, ∑ b, W.rowFlux i B (G b) b x ∂τ) = 0 := by rw [integral_finsetSum _ (fun b _ => ig b)]; simp [τ,z]
  simp_rw [equal] at vanish
  rw [integral_add ih integrableFlux] at vanish
  linarith

theorem smooth_trace_reciprocity (u v : Space (m+1) → ℝ) (cu : ContDiff ℝ 2 u) (cv : ContDiff ℝ 2 v)
    (loc : W.Localized u ∨ W.Localized v) :
    (∫ x, u x*W.traceOperator i B (actualHessian v) x ∂W.traceMass i B) =
      ∫ x, v x*W.traceOperator i B (actualHessian u) x ∂W.traceMass i B := by
  rw [W.smooth_trace_green i B u v cu cv loc,W.smooth_trace_green i B v u cv cu loc.symm]
  simp_rw [W.fluxForm_symm i B u v]

end AFEquality.Extrusion.MixedChartWindow
