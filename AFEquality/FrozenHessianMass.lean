/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.LocalHessianOrder
import AFEquality.DirectionalHessian

/-! Quadratic tests and local freezing of the Euclidean mixed Hessian. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {m : ℕ} (W : MixedChartWindow (m+1))
abbrev Bilinear (n : ℕ) := Space n →L[ℝ] Space n →L[ℝ] ℝ

def quadraticDC (A : Bilinear (m+1)) : W.dcSpace :=
  ∑ a, ∑ b, A (coordinateAxis a) (coordinateAxis b) • W.quadraticPairMap (coordinateAxis a) (coordinateAxis b)

theorem quadraticDC_eval (A : Bilinear (m+1)) (x : Space (m+1)) : (W.quadraticDC A).val x = quadraticTest A x := by
  have basis : ∑ j, x j • coordinateAxis j = x := by
    simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin (m+1)) ℝ).sum_repr x
  have expand : A x x = ∑ a, ∑ b, (x a)*(x b)*A (coordinateAxis a) (coordinateAxis b) := by
    calc A x x = A (∑ j, x j • coordinateAxis j) (∑ j, x j • coordinateAxis j) := by rw [basis]
         _ = _ := by
           simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
           rw [Finset.sum_comm]
           apply Finset.sum_congr rfl
           intro j _
           apply Finset.sum_congr rfl
           intro l _; ring
  change (W.quadraticDC A).val x = A x x/2
  rw [expand]
  simp only [quadraticDC,Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    W.quadraticPairMap_apply,coordinateAxis,EuclideanSpace.inner_single_right,conj_trivial,one_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _; ring

def quadraticDCMap : Bilinear (m+1) →ₗ[ℝ] W.dcSpace where
  toFun := W.quadraticDC
  map_add' A B := Subtype.ext (funext fun x => by
    change (W.quadraticDC (A+B)).val x=(W.quadraticDC A).val x+(W.quadraticDC B).val x
    rw [W.quadraticDC_eval,W.quadraticDC_eval,W.quadraticDC_eval]
    change (A x x+B x x)/2=A x x/2+B x x/2; ring)
  map_smul' c A := Subtype.ext (funext fun x => by
    change (W.quadraticDC (c • A)).val x = c*(W.quadraticDC A).val x
    rw [W.quadraticDC_eval,W.quadraticDC_eval]
    change (c*A x x)/2=c*(A x x/2); ring)

theorem quadraticDC_inner : W.quadraticDCMap (innerSL ℝ) = W.ofEntry W.isotropicQuadratic := by
  apply Subtype.ext; funext x
  change (W.quadraticDC (innerSL ℝ)).val x=‖x‖^2/2
  rw [W.quadraticDC_eval]
  change ⟪x,x⟫/2=‖x‖^2/2
  rw [real_inner_self_eq_norm_sq]

variable (i : Fin (m+2)) (B : Fin m → W.Entry)

theorem mixedOperator_quadratic (A : Bilinear (m+1)) :
    W.mixedOperator i B (W.quadraticDCMap A) =
      ∑ a, ∑ b, A (coordinateAxis a) (coordinateAxis b) • W.mixedHessianTensor i B (coordinateAxis a) (coordinateAxis b) := by
  change W.mixedOperator i B (∑ a, ∑ b, _ • _) = _
  simp only [map_sum,map_smul]; rfl

/-- On any smaller window where the Hessian of a smooth test is within ε of A,
its mixed mass differs on every Borel set from the frozen tensor contraction by at most ε times the trace mass. -/
theorem frozen_hessian_mass (V : MixedChartWindow (m+1)) (dom : V.domain ⊆ W.domain) (region : V.region ⊆ W.region)
    (f : W.dcSpace) (smooth : ContDiff ℝ 2 f.val) (A : Bilinear (m+1)) (ε : ℝ)
    (bound : ∀ x ∈ V.domain, ‖actualHessian f.val x-A‖ ≤ ε) {D : Set (Space (m+1))} (meas : MeasurableSet D) (sub : D ⊆ interior V.region) :
    |W.mixedOperator i B f D - W.mixedOperator i B (W.quadraticDCMap A) D| ≤ ε*(W.mass i (Fin.cons W.isotropicQuadratic B)).real D := by
  obtain ⟨lo,hi⟩ := convexOn_quadratic_sandwich f.val smooth V.convex A ε bound
  have eq (C : Bilinear (m+1)) : (W.quadraticDCMap C).val = quadraticTest C := funext (W.quadraticDC_eval C)
  have low : ConvexOn ℝ V.domain (f-W.quadraticDCMap (A-ε • innerSL ℝ)).val := by
    change ConvexOn ℝ V.domain (f.val-(W.quadraticDCMap _).val)
    rw [eq]; exact lo
  have high : ConvexOn ℝ V.domain (W.quadraticDCMap (A+ε • innerSL ℝ)-f).val := by
    change ConvexOn ℝ V.domain ((W.quadraticDCMap _).val-f.val)
    rw [eq]; exact hi
  have l := W.mixedOperator_local_nonneg V i dom region B _ low meas sub
  have h := W.mixedOperator_local_nonneg V i dom region B _ high meas sub
  have minus : W.quadraticDCMap (A - ε • (innerSL ℝ : Bilinear (m+1))) =
      W.quadraticDCMap A - ε • W.ofEntry W.isotropicQuadratic := by
    apply Subtype.ext; funext x
    change (W.quadraticDC (A-ε • innerSL ℝ)).val x = (W.quadraticDC A).val x-ε*(‖x‖^2/2)
    rw [W.quadraticDC_eval,W.quadraticDC_eval]
    change (A x x-ε*⟪x,x⟫)/2=A x x/2-ε*(‖x‖^2/2)
    rw [real_inner_self_eq_norm_sq]; ring
  rw [minus] at l
  simp only [map_sub,map_add,map_smul,W.quadraticDC_inner,W.mixedOperator_convex,
    _root_.sub_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul,Measure.toSignedMeasure_apply_measurable meas] at l h
  exact abs_le.mpr ⟨by linarith only [l],by linarith only [h]⟩

end AFEquality.Extrusion.MixedChartWindow
