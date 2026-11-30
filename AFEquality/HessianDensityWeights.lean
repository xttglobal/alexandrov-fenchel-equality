/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FrozenHessianMass
import AFEquality.MixedHessianFlux
import AFEquality.LocalMeasureEstimate

/-! The canonical matrix measure with continuously varying coefficients on a compact chart window. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set MeasureTheory
open scoped ENNReal

variable {m : ℕ} (W : MixedChartWindow (m+1)) (i : Fin (m+2)) (B : Fin m → W.Entry)
abbrev coefficient (a b : Fin (m+1)) := W.mixedHessianTensor i B (coordinateAxis a) (coordinateAxis b)
abbrev traceMass := W.mass i (Fin.cons W.isotropicQuadratic B)

theorem coefficient_variation_le (a b : Fin (m+1)) :
    (W.coefficient i B a b).variation ≤ W.traceMass i B := by
  apply VectorMeasure.variation_le_of_forall_enorm_le
  intro D hD
  apply (ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top _ _)).mp
  simpa [coefficient,traceMass,Measure.real,Real.norm_eq_abs] using W.mixedHessianTensor_abs_le_trace i B a b hD

instance coefficient_variation_finite (a b : Fin (m+1)) :
    IsFiniteMeasure (W.coefficient i B a b).variation := isFiniteMeasure_of_le _ (W.coefficient_variation_le i B a b)

abbrev component (A : Space (m+1) → Bilinear (m+1)) (a b : Fin (m+1)) (x : Space (m+1)) :=
  A x (coordinateAxis a) (coordinateAxis b)

def boundedComponent (A : Space (m+1) → Bilinear (m+1)) (a b : Fin (m+1)) :=
  W.region.indicator (component A a b)

theorem component_continuous {A : Space (m+1) → Bilinear (m+1)} (h : Continuous A) (a b : Fin (m+1)) :
    Continuous (component A a b) := (h.clm_apply continuous_const).clm_apply continuous_const

theorem component_integrable {A : Space (m+1) → Bilinear (m+1)} (h : Continuous A) (a b : Fin (m+1)) :
    (W.coefficient i B a b).Integrable (W.boundedComponent A a b) := by
  apply IntegrableOn.integrable_indicator _ W.compact.measurableSet
  exact (component_continuous h a b).continuousOn.integrableOn_compact W.compact

def weightedCoefficient (A : Space (m+1) → Bilinear (m+1)) (a b : Fin (m+1)) : SignedMeasure (Space (m+1)) :=
  (W.coefficient i B a b).withDensity (W.boundedComponent A a b) (ContinuousLinearMap.lsmul ℝ ℝ)

def hessianDensity (A : Space (m+1) → Bilinear (m+1)) : SignedMeasure (Space (m+1)) :=
  ∑ a, ∑ b, W.weightedCoefficient i B A a b

theorem coefficient_freeze {A : Space (m+1) → Bilinear (m+1)} (h : Continuous A)
    (a b : Fin (m+1)) {D : Set (Space (m+1))} (ms : MeasurableSet D) (sub : D ⊆ W.region)
    {x : Space (m+1)} {ε : ℝ} (pos : 0 ≤ ε) (delta : ∀ y ∈ D, ‖A y-A x‖ ≤ ε) :
    |W.weightedCoefficient i B A a b D - component A a b x * W.coefficient i B a b D| ≤ ε*(W.traceMass i B).real D := by
  let ν := W.coefficient i B a b
  let h₁ := W.boundedComponent A a b
  let c := component A a b x
  let pairing : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have unit (j : Fin (m+1)) : ‖coordinateAxis j‖=1 := by simp [coordinateAxis]
  have variation : ν.variation.real D ≤ (W.traceMass i B).real D :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr (W.coefficient_variation_le i B a b D)
  have err (y) (hy : y ∈ D) : ‖h₁ y-c‖ ≤ ε := by
    change ‖W.region.indicator _ y-_‖ ≤ ε
    rw [Set.indicator_of_mem (sub hy)]
    have norm := (A y-A x).le_opNorm₂ (coordinateAxis a) (coordinateAxis b)
    simp only [unit,mul_one] at norm
    exact norm.trans (delta y hy)
  have bound := VectorMeasure.norm_setIntegral_le_of_norm_le_const (B:=pairing) (μ:=ν) err
  have hc : Integrable (fun _ : Space (m+1) => c) (ν.restrict D).variation := integrable_const _
  have ih : ν.Integrable h₁ := W.component_integrable i B h a b
  have integral : (∫ᵛ y in D, h₁ y-c ∂[pairing; ν]) =
      W.weightedCoefficient i B A a b D - c * ν D := by
    calc
      _ = (∫ᵛ y in D, h₁ y ∂[pairing;ν]) - (∫ᵛ _ in D, c ∂[pairing;ν]) :=
        VectorMeasure.integral_fun_sub (B:=pairing) ih.restrict hc
      _ = _ := by
        rw [VectorMeasure.setIntegral_const]
        exact congrArg₂ (·-·) (VectorMeasure.withDensity_apply (B:=pairing) (s:=D) ih).symm rfl
  rw [integral,Real.norm_eq_abs] at bound
  have op : ‖pairing‖ = 1 := ContinuousLinearMap.opNorm_lsmul ℝ ℝ
  rw [op,mul_one] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left variation pos)

end AFEquality.Extrusion.MixedChartWindow
