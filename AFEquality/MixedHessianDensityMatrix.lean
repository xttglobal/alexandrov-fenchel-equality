/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.HessianDensityWeights
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! The Radon–Nikodym matrix of the canonical mixed Hessian, with a common conull set of positive semidefiniteness. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set MeasureTheory TopologicalSpace
open scoped ENNReal
variable {m : ℕ} (W : MixedChartWindow (m+1)) (i : Fin (m+2)) (B : Fin m → W.Entry)

def hessianCoefficientDensity (a b : Fin (m+1)) := (W.coefficient i B a b).rnDeriv (W.traceMass i B)

theorem hessianCoefficientDensity_rep (a b : Fin (m+1)) :
    (W.traceMass i B).withDensityᵥ (W.hessianCoefficientDensity i B a b) = W.coefficient i B a b := by
  apply SignedMeasure.withDensityᵥ_rnDeriv_eq
  apply VectorMeasure.AbsolutelyContinuous.mk
  intro D hD z
  have zero : W.traceMass i B D=0 := by simpa [Measure.toENNRealVectorMeasure_apply_measurable hD] using z
  have bound := W.mixedHessianTensor_abs_le_trace i B a b hD
  simp only [Measure.real,zero,ENNReal.toReal_zero,abs_nonpos_iff] at bound
  exact bound

theorem hessianCoefficientDensity_setIntegral (a b : Fin (m+1)) {D : Set (Space (m+1))} (ms : MeasurableSet D) :
    (∫ x in D, W.hessianCoefficientDensity i B a b x ∂W.traceMass i B) = W.coefficient i B a b D := by
  calc
    _ = (W.traceMass i B).withDensityᵥ (W.hessianCoefficientDensity i B a b) D :=
      (withDensityᵥ_apply (f:=W.hessianCoefficientDensity i B a b) (SignedMeasure.integrable_rnDeriv _ _) ms).symm
    _ = _ := congrArg (fun ν : SignedMeasure (Space (m+1)) => ν D) (W.hessianCoefficientDensity_rep i B a b)

theorem coefficient_density_abs_le_one (a b : Fin (m+1)) :
    ∀ᵐ x ∂W.traceMass i B, |W.hessianCoefficientDensity i B a b x| ≤ 1 := by
  let d := W.hessianCoefficientDensity i B a b
  let τ := W.traceMass i B
  have di : Integrable d τ := SignedMeasure.integrable_rnDeriv _ _
  have upper : d ≤ᵐ[τ] fun _ => (1:ℝ) := by
    apply ae_le_of_forall_setIntegral_le di (integrable_const 1)
    intro D ms _
    rw [W.hessianCoefficientDensity_setIntegral i B a b ms,setIntegral_const,smul_eq_mul,mul_one]
    exact (abs_le.mp (W.mixedHessianTensor_abs_le_trace i B a b ms)).2
  have lower : (fun _ => (-1:ℝ)) ≤ᵐ[τ] d := by
    apply ae_le_of_forall_setIntegral_le (integrable_const (-1)) di
    intro D ms _
    rw [W.hessianCoefficientDensity_setIntegral i B a b ms,setIntegral_const,smul_eq_mul,mul_neg,mul_one]
    exact (abs_le.mp (W.mixedHessianTensor_abs_le_trace i B a b ms)).1
  filter_upwards [lower,upper] with x a b using abs_le.mpr ⟨a,b⟩

theorem tensor_coordinate_expansion (v w : Space (m+1)) (D : Set (Space (m+1))) :
    W.mixedHessianTensor i B v w D = ∑ a, ∑ b, v a*w b*W.coefficient i B a b D := by
  have repr (x : Space (m+1)) : ∑ j, x j • coordinateAxis j=x := by
    simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin (m+1)) ℝ).sum_repr x
  let T := W.mixedHessianTensor i B
  calc
    _ = T (∑ a, v a • coordinateAxis a) (∑ b, w b • coordinateAxis b) D := by rw [repr,repr]
    _ = _ := by
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      change _ = _*_*T (coordinateAxis a) (coordinateAxis b) D
      ring

def densityForm (x v w : Space (m+1)) := ∑ a, ∑ b, v a*w b*W.hessianCoefficientDensity i B a b x

theorem integral_densityForm (v w : Space (m+1)) {D : Set (Space (m+1))} (ms : MeasurableSet D) :
    (∫ x in D, W.densityForm i B x v w ∂W.traceMass i B) = W.mixedHessianTensor i B v w D := by
  let f (a b : Fin (m+1)) (x : Space (m+1)) := v a*w b*W.hessianCoefficientDensity i B a b x
  have ig (a b : Fin (m+1)) : IntegrableOn (f a b) D (W.traceMass i B) :=
    ((SignedMeasure.integrable_rnDeriv (W.coefficient i B a b) (W.traceMass i B)).const_mul (v a*w b)).integrableOn
  have row (a) : IntegrableOn (fun x => ∑ b, f a b x) D (W.traceMass i B) :=
    integrable_finsetSum _ (fun b _ => ig a b)
  change (∫ x in D, ∑ a, ∑ b, f a b x ∂W.traceMass i B) = _
  rw [integral_finsetSum _ (fun a _ => row a),W.tensor_coordinate_expansion i B v w D]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => ig a b)]
  simp only [f,integral_const_mul,W.hessianCoefficientDensity_setIntegral i B _ _ ms]

theorem densityForm_pos_ae :
    ∀ᵐ x ∂W.traceMass i B, ∀ v : Space (m+1), 0 ≤ W.densityForm i B x v v := by
  obtain ⟨d,count,dense⟩ := exists_countable_dense (Space (m+1))
  have single (v : Space (m+1)) : ∀ᵐ x ∂W.traceMass i B, 0 ≤ W.densityForm i B x v v := by
    apply ae_nonneg_of_forall_setIntegral_nonneg
    · exact integrable_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ =>
        (SignedMeasure.integrable_rnDeriv _ _).const_mul (v a*v b)))
    · intro D ms _
      rw [W.integral_densityForm i B v v ms]
      exact W.mixedHessianTensor_pos i B v ms
  have all := (ae_ball_iff count).2 (fun v _ => single v)
  filter_upwards [all] with x hx
  have cont : Continuous (fun v => W.densityForm i B x v v) := by
    unfold densityForm
    fun_prop
  exact fun v => closure_minimal hx (isClosed_le continuous_const cont) (dense v)

end AFEquality.Extrusion.MixedChartWindow
