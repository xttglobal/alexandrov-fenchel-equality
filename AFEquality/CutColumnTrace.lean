/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.TraceGreen

/-! Exact trace integral for a cut column and the weak product rule for a compact test. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set MeasureTheory
variable {m : ℕ} (W : MixedChartWindow (m+1)) (i : Fin (m+2)) (B : Fin m → W.Entry)

theorem rowFlux_zero_off {u : Space (m+1) → ℝ} {x : Space (m+1)} (out : x ∉ tsupport u) (b : Fin (m+1)) :
    W.rowFlux i B u b x=0 := by simp [rowFlux,axisDerivative,fderiv_of_notMem_tsupport ℝ out]

theorem cut_column_trace {E : Set (Space (m+1))} (ms : MeasurableSet E) (u : Space (m+1) → ℝ)
    (cu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (b : Fin (m+1)) :
    (∑ a, ∫ᵛ x, axisDerivative u a x ∂•((W.coefficient i B a b).restrict E)) =
      ∫ x in E, W.rowFlux i B u b x ∂W.traceMass i B := by
  let τ := W.traceMass i B
  have db (a : Fin (m+1)) : BoundedBorel (axisDerivative u a) := by
    have ct := (cu.continuous_fderiv (by decide)).clm_apply (continuous_const (y:=coordinateAxis a))
    have bd := BoundedBorel.compact_indicator hc ct
    have e : (tsupport u).indicator (axisDerivative u a)=axisDerivative u a := by
      funext x; by_cases h : x ∈ tsupport u
      · exact indicator_of_mem h _
      · simp [indicator_of_notMem h,axisDerivative,fderiv_of_notMem_tsupport ℝ h]
    exact e ▸ bd
  have h (a : Fin (m+1)) : (∫ᵛ x, axisDerivative u a x ∂•((W.coefficient i B a b).restrict E)) =
      ∫ x in E, axisDerivative u a x*W.clippedDensity i B a b x ∂τ := by
    rw [←VectorMeasure.integral_indicator ms,W.coefficient_integral_trace i B a b _ ((db a).indicator ms),←integral_indicator ms]
    apply integral_congr_ae
    filter_upwards [W.clippedDensity_eq i B a b] with x eq
    by_cases mem : x ∈ E <;> simp [indicator_apply,mem,eq]
  simp only [h,rowFlux]
  exact (integral_finsetSum _ fun a _ => (((db a).mul (W.clippedDensity_bounded i B a b)).integrable τ).integrableOn).symm

theorem rowFlux_product (u v : Space (m+1) → ℝ) (cu : ContDiff ℝ 1 u) (cv : ContDiff ℝ 1 v)
    (b : Fin (m+1)) (x : Space (m+1)) : W.rowFlux i B (fun y => u y*v y) b x =
      u x*W.rowFlux i B v b x + v x*W.rowFlux i B u b x := by
  simp only [rowFlux,axisDerivative,fderiv_fun_mul (cu.differentiable (by decide) x) (cv.differentiable (by decide) x),
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _; ring

theorem test_times_rowFlux (u f : Space (m+1) → ℝ) (cu : ContDiff ℝ 1 u) (cf : ContDiff ℝ 1 f)
    (loc : W.Localized f) (b : Fin (m+1)) :
    (∫ x in tsupport f, u x*W.rowFlux i B f b x ∂W.traceMass i B) =
      -(∫ x in tsupport f, f x*W.rowFlux i B u b x ∂W.traceMass i B) := by
  let v := fun x => f x*u x
  let K := tsupport f
  let τ := W.traceMass i B
  have sub : tsupport v ⊆ K := tsupport_mul_subset_left
  have vi : IntegrableOn (W.rowFlux i B v b) K τ :=
    ((W.rowFlux_bounded i B (cf.mul cu) loc.1.mul_right b).integrable _).integrableOn
  have zu := W.rowFlux_zero i B (cf.mul cu) loc.1.mul_right (sub.trans loc.2) b
  have iz : (∫ x in K, W.rowFlux i B v b x ∂τ) = 0 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x out => W.rowFlux_zero_off i B (fun h => out (sub h)) b)).trans zu
  have a : IntegrableOn (fun x => u x*W.rowFlux i B f b x) K τ := by
    have q := ((BoundedBorel.compact_indicator loc.1 cu.continuous).mul (W.rowFlux_bounded i B cf loc.1 b)).integrable τ
    exact q.integrableOn.congr ((ae_restrict_mem loc.1.measurableSet).mono fun x hx => by simp only [indicator_of_mem hx])
  have eq (x) := W.rowFlux_product i B f u cf cu b x
  have d : IntegrableOn (fun x => f x*W.rowFlux i B u b x) K τ := by
    apply (vi.sub a).congr
    filter_upwards with x
    change W.rowFlux i B v b x-u x*W.rowFlux i B f b x=_
    rw [show W.rowFlux i B v b x=_ from eq x]
    ring
  change (∫ x in K, W.rowFlux i B (fun x => f x*u x) b x ∂τ) = 0 at iz
  simp_rw [eq] at iz
  rw [integral_add d a] at iz
  linarith

end AFEquality.Extrusion.MixedChartWindow
