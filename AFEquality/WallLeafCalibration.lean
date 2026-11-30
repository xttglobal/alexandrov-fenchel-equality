/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallLeafQuadratic
import AFEquality.HessianDensityWeights
import AFEquality.ScalarDensityIntegral
import AFEquality.WallEdgeTensor

/-! Identification of the planar mixed Alexandrov tensor with the cofactor
of the distributional Hessian, including the singular part of the Hessian. -/

noncomputable section
namespace AFEquality.Extrusion.WallLeaf
open Set MeasureTheory MixedChartWindow WallEdge
open scoped ContDiff NNReal

variable (V : MixedChartWindow 2) (i : Fin 3) (U : V.Entry)

/-- Twice the canonical planar mixed Hessian, in the coordinate basis. -/
def planarCofactor : Tensor 2 := fun j k => (2:ℝ) • V.mixedHessianTensor i (fun _ => U) (axis j) (axis k)

/-- The inverse cofactor in two dimensions. -/
def planarHessian : Tensor 2 := cofactor (planarCofactor V i U)

theorem cofactor_planarHessian : cofactor (planarHessian V i U) = planarCofactor V i U := by
  funext a b
  fin_cases a <;> fin_cases b <;> simp [planarHessian,cofactor]

private theorem partial_hess {f : Space 2 → ℝ} (hf : ContDiff ℝ ∞ f) (a b : Fin 2) (x : Space 2) :
    component (actualHessian f) a b x = partialD a (partialD b f) x := by
  have d := (hf.fderiv_right (by simp : ∞ + 1 ≤ ∞)).differentiable (by simp)
  unfold partialD
  rw [fderiv_clm_apply (d x) (differentiableAt_const (axis b))]
  simp [component,actualHessian,axis,coordinateAxis]

abbrev QuadraticIBP :=
  ∀ (a : Space 2) (f : Space 2 → ℝ), TestOn (interior V.region) f →
    (∫ x, f x ∂pairMass V i U (V.rankOneQuadratic a)) =
      ∑ j : Fin 2, ∑ k : Fin 2, ∫ᵛ x, U.val x * component (actualHessian f) j k x
        ∂•(V.coefficient i (fun _ => V.rankOneQuadratic a) j k)

private theorem diag_ibp (ibp : QuadraticIBP V i U) (f : Space 2 → ℝ) (hf : TestOn (interior V.region) f) (a : Space 2) :
    (∫ᵛ x, f x ∂•(V.mixedHessianTensor i (fun _ => U) a a)) =
      ∑ j : Fin 2, ∑ k : Fin 2, (wedge (axis j) a * wedge (axis k) a / 2) *
        ∫ x, U.val x * partialD j (partialD k f) x := by
  rw [V.mixedHessianTensor_diagonal,scalar_signed_integral]
  change (∫ x, f x ∂pairMass V i (V.rankOneQuadratic a) U) = _
  rw [pairMass_comm]
  refine (ibp a f hf).trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_)
  rw [show V.coefficient i (fun _ => V.rankOneQuadratic a) j k = _ from
    quadratic_tensor V i a (axis j) (axis k),VectorMeasure.integral_smul_vectorMeasure,scalar_signed_integral]
  simp_rw [partial_hess hf.1]
  change _ * (∫ x in interior V.region, U.val x * partialD j (partialD k f) x) = _
  congr 1
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
    (fun h => hx (((hf.partialD k).partialD j).2.2 h)))

/-- The constructed matrix satisfies the defining distributional second
derivative identity on every smooth compactly supported test. -/
theorem planarHessian_of_quadratic_tests (ibp : QuadraticIBP V i U) : IsHessianOn (planarHessian V i U) U.val (interior V.region) := by
  intro j k f hf
  let T := V.mixedHessianTensor i (fun _ => U)
  let F := fun a b : Fin 2 => ∫ᵛ x, f x ∂•(T (axis a) (axis b))
  let D := fun a b : Fin 2 => ∫ x, U.val x * partialD a (partialD b f) x
  have integ (s : SignedMeasure (Space 2)) : s.Integrable f := by
    letI := signed_variation_finite s
    exact hf.1.continuous.integrable_of_hasCompactSupport hf.2.1
  have self (a : Space 2) : (∫ᵛ x, f x ∂•(T a a)) =
      (wedge (axis 0) a * wedge (axis 0) a / 2) * D 0 0 +
      (wedge (axis 0) a * wedge (axis 1) a / 2) * D 0 1 +
      ((wedge (axis 1) a * wedge (axis 0) a / 2) * D 1 0 +
      (wedge (axis 1) a * wedge (axis 1) a / 2) * D 1 1) := by
    simpa only [Fin.sum_univ_two] using diag_ibp V i U ibp f hf a
  have z := self (axis 0)
  have o := self (axis 1)
  have s := self (axis 0+axis 1)
  simp only [map_add,LinearMap.add_apply,VectorMeasure.integral_add_vectorMeasure (integ _) (integ _)] at s
  change F 0 0 = _ at z
  change F 1 1 = _ at o
  change F 0 0 + F 1 0 + (F 0 1 + F 1 1) = _ at s
  have ds : D 1 0 = D 0 1 := by simp only [D,partialD_comm hf.1 1 0]
  have fs : F 1 0 = F 0 1 := by simp only [F,T,V.mixedHessianTensor_symm i (fun _ => U) (axis 1) (axis 0)]
  norm_num [wedge,axis,Pi.single_apply,ds,fs] at z o s
  fin_cases j <;> fin_cases k
  · change (∫ᵛ x, f x ∂•((2:ℝ) • T (axis 1) (axis 1))) = D 0 0
    rw [VectorMeasure.integral_smul_vectorMeasure]; change 2 * F 1 1 = _; linarith only [o]
  · change (∫ᵛ x, f x ∂•(-((2:ℝ) • T (axis 1) (axis 0)))) = D 0 1
    rw [VectorMeasure.integral_neg_vectorMeasure,VectorMeasure.integral_smul_vectorMeasure]
    change -(2 * F 1 0) = _; linarith only [z,o,s,fs]
  · change (∫ᵛ x, f x ∂•(-((2:ℝ) • T (axis 0) (axis 1)))) = D 1 0
    rw [VectorMeasure.integral_neg_vectorMeasure,VectorMeasure.integral_smul_vectorMeasure]
    change -(2 * F 0 1) = _; linarith only [z,o,s,ds]
  · change (∫ᵛ x, f x ∂•((2:ℝ) • T (axis 0) (axis 0))) = D 1 1
    rw [VectorMeasure.integral_smul_vectorMeasure]; change 2 * F 0 0 = _; linarith only [z]

end AFEquality.Extrusion.WallLeaf
