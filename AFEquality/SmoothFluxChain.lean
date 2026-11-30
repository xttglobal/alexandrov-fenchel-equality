/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.TraceGreen
import AFEquality.ExponentialFluxLayer
import AFEquality.FluxPlateau

/-! The differential chain rules for the mixed Hessian contracted against its
canonical trace density. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory
open scoped ContDiff

theorem fluxWeight_smooth (δ : ℝ) : ContDiff ℝ ∞ (fluxWeight δ) :=
  Real.contDiff_exp.comp (contDiff_id.neg.div_const δ)

theorem fluxWeight_deriv (δ t : ℝ) : deriv (fluxWeight δ) t = -(fluxWeight δ t)/δ := by
  have e : HasDerivAt (fluxWeight δ) (fluxWeight δ t * (-1 / δ)) t :=
    (((hasDerivAt_id' t).neg.div_const δ).exp)
  rw [e.deriv]; ring

theorem fluxWeight_second (δ t : ℝ) : deriv (deriv (fluxWeight δ)) t = fluxWeight δ t/δ^2 := by
  rw [show deriv (fluxWeight δ) = (fun t => -(fluxWeight δ t)/δ) from funext (fluxWeight_deriv δ)]
  have e := ((((fluxWeight_smooth δ).differentiable (by simp) t).hasDerivAt.neg.div_const δ)).deriv
  calc
    _ = -deriv (fluxWeight δ) t/δ := e
    _ = _ := by rw [fluxWeight_deriv]; ring

namespace Extrusion.MixedChartWindow
variable {m : ℕ} (W : MixedChartWindow (m+1)) (i : Fin (m+2)) (B : Fin m → W.Entry)

theorem fluxForm_nonnegative (u : Space (m+1) → ℝ) : ∀ᵐ x ∂W.traceMass i B, 0≤W.fluxForm i B u u x := by
  have h := (ae_all_iff.mpr fun a : Fin (m+1) => ae_all_iff.mpr fun b : Fin (m+1) => W.clippedDensity_eq i B a b)
  filter_upwards [h,W.densityForm_pos_ae i B] with x hx pos
  let v : Space (m+1) := WithLp.toLp 2 (fun a => axisDerivative u a x)
  simpa only [fluxForm,hx,densityForm,v] using pos v

theorem traceOperator_sub (u v : Space (m+1) → ℝ) (cu : ContDiff ℝ 2 u) (cv : ContDiff ℝ 2 v) (x : Space (m+1)) :
    W.traceOperator i B (actualHessian (fun y => u y - v y)) x =
      W.traceOperator i B (actualHessian u) x - W.traceOperator i B (actualHessian v) x := by
  have d : fderiv ℝ (fun y => u y-v y) = fun y => fderiv ℝ u y - fderiv ℝ v y :=
    funext fun y => fderiv_fun_sub (cu.differentiable (by decide) y) (cv.differentiable (by decide) y)
  have dd : actualHessian (fun y => u y-v y) x = actualHessian u x-actualHessian v x := by
    unfold actualHessian; rw [d,fderiv_fun_sub ((cu.fderiv_right (m:=1) (by decide)).differentiable (by decide) x)
      ((cv.fderiv_right (m:=1) (by decide)).differentiable (by decide) x)]
  simp only [traceOperator,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  by_cases mem : x ∈ W.region
  · simp [boundedComponent,indicator_of_mem mem,component,dd,sub_mul]
  · simp [boundedComponent,indicator_of_notMem mem]

theorem traceOperator_comp_on (Φ : ℝ → ℝ) (w : Space (m+1) → ℝ)
    (cΦ : ContDiff ℝ 2 Φ) (cw : ContDiff ℝ 2 w) {x : Space (m+1)} (mem : x ∈ W.region) :
    W.traceOperator i B (actualHessian (fun y => Φ (w y))) x =
      deriv Φ (w x)*W.traceOperator i B (actualHessian w) x+
      deriv (deriv Φ) (w x)*W.fluxForm i B w w x := by
  simp only [traceOperator,fluxForm,Finset.mul_sum,← Finset.sum_add_distrib,boundedComponent,indicator_of_mem mem,component,actualHessian_comp_scalar Φ w cΦ cw]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  unfold axisDerivative
  ring

theorem fluxWeight_trace_identity {δ : ℝ} (pos : 0<δ) (u v : Space (m+1) → ℝ)
    (cu : ContDiff ℝ 2 u) (cv : ContDiff ℝ 2 v) {x : Space (m+1)} (mem : x ∈ W.region) :
    let w := fun y => u y - v y
    δ^2 * W.traceOperator i B (actualHessian (fun y => fluxWeight δ (w y))) x =
      fluxWeight δ (w x)*W.fluxForm i B w w x -
      δ*fluxWeight δ (w x)*W.traceOperator i B (actualHessian u) x +
      δ*fluxWeight δ (w x)*W.traceOperator i B (actualHessian v) x := by
  dsimp only
  rw [W.traceOperator_comp_on i B _ _ ((fluxWeight_smooth δ).of_le (by decide)) (cu.sub cv) mem,fluxWeight_deriv,
    fluxWeight_second,W.traceOperator_sub i B u v cu cv]
  field_simp; ring

theorem partial_plateau {δ : ℝ} (w : Space (m+1) → ℝ) (cw : ContDiff ℝ 1 w) (a : Fin (m+1)) (x : Space (m+1)) :
    axisDerivative (fun y => fluxPlateau (w y/δ)) a x = (deriv fluxPlateau (w x/δ)/δ)*axisDerivative w a x := by
  have dw : HasFDerivAt (fun y => w y / δ) (δ⁻¹ • fderiv ℝ w x) x := by
    simpa only [div_eq_mul_inv,Pi.smul_def,smul_eq_mul,mul_comm] using ((cw.differentiable (by decide) x).hasFDerivAt.const_smul (δ⁻¹))
  have hd := ((fluxPlateau_smooth.differentiable (by simp) (w x/δ)).hasDerivAt.comp_hasFDerivAt x dw).fderiv
  have he := congrArg (fun t : Space (m+1) →L[ℝ] ℝ => t (coordinateAxis a)) hd
  simpa [Function.comp_def,axisDerivative,smul_eq_mul,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using he

theorem fluxForm_plateau {δ : ℝ} (w : Space (m+1) → ℝ) (cw : ContDiff ℝ 1 w) (x : Space (m+1)) :
    let f := fun y => fluxPlateau (w y/δ)
    W.fluxForm i B f f x=(deriv fluxPlateau (w x/δ)/δ)^2*W.fluxForm i B w w x := by
  dsimp only
  simp only [fluxForm,partial_plateau _ cw,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

end Extrusion.MixedChartWindow
end AFEquality
