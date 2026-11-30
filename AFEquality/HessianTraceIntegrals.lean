/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MixedHessianDensityMatrix
import AFEquality.ScalarDensityIntegral
import AFEquality.HessianDensity

/-! Integration of bounded Borel functions against mixed-Hessian entries uses
the common trace measure and its positive semidefinite density matrix. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set MeasureTheory
variable {m : ℕ} (W : MixedChartWindow (m+1)) (i : Fin (m+2)) (B : Fin m → W.Entry)

theorem coefficient_integral_trace (a b : Fin (m+1)) (f : Space (m+1) → ℝ) (hf : BoundedBorel f) :
    (∫ᵛ x, f x ∂•(W.coefficient i B a b)) =
      ∫ x, f x*W.hessianCoefficientDensity i B a b x ∂W.traceMass i B := by
  let τ := W.traceMass i B
  let d := W.hessianCoefficientDensity i B a b
  let r := fun x => max (-1:ℝ) (min (d x) 1)
  have mD : Measurable d := SignedMeasure.measurable_rnDeriv _ _
  have bound : BoundedBorel r := by
    refine ⟨measurable_const.max (mD.min measurable_const),1,fun x => ?_⟩
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩
  have ae : r =ᵐ[τ] d := by
    filter_upwards [W.coefficient_density_abs_le_one i B a b] with x hx
    exact (congrArg (max (-1:ℝ)) (min_eq_left (abs_le.mp hx).2)).trans (max_eq_right (abs_le.mp hx).1)
  have rep : τ.withDensityᵥ r = W.coefficient i B a b :=
    (WithDensityᵥEq.congr_ae ae).trans (W.hessianCoefficientDensity_rep i B a b)
  rw [←rep,scalar_density_positive τ r f bound hf]
  exact integral_congr_ae (ae.mono fun x h => congrArg (f x * ·) h)

theorem densityForm_symm (x v w : Space (m+1)) : W.densityForm i B x v w = W.densityForm i B x w v := by
  unfold densityForm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have symm : W.hessianCoefficientDensity i B b a = W.hessianCoefficientDensity i B a b :=
    congrArg (fun M : SignedMeasure (Space (m+1)) => M.rnDeriv (W.traceMass i B)) (W.mixedHessianTensor_symm i B _ _)
  rw [symm]; ring

theorem densityForm_pencil (x v w : Space (m+1)) (t : ℝ) :
    W.densityForm i B x (v+t • w) (v+t • w) =
      W.densityForm i B x v v + 2*t*W.densityForm i B x v w + t^2*W.densityForm i B x w w := by
  have eq : W.densityForm i B x (v+t • w) (v+t • w) =
      W.densityForm i B x v v+t*W.densityForm i B x v w+
      t*W.densityForm i B x w v+t^2*W.densityForm i B x w w := by
    simp only [densityForm,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [eq,W.densityForm_symm i B x w v]; ring

end AFEquality.Extrusion.MixedChartWindow
