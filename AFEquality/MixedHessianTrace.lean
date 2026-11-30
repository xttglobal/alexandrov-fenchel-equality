/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MixedHessianTensor

/-! Trace identification and domination of every mixed-Hessian coefficient by the trace measure. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {m : ℕ} (W : MixedChartWindow (m+1))

abbrev coordinateAxis (a : Fin (m+1)) : Space (m+1) := EuclideanSpace.single a (1:ℝ)

private theorem sum_quadratics :
    (∑ j : Fin (m+1), (W.rankOneQuadratic (coordinateAxis j)).val) = fun x => ‖x‖^2/2 := by
  funext x
  simp only [Finset.sum_apply,rankOneQuadratic,coordinateAxis,EuclideanSpace.inner_single_right,
    conj_trivial,one_mul,EuclideanSpace.real_norm_sq_eq,Finset.sum_div]

def isotropicQuadratic : W.Entry := ⟨fun x => ‖x‖^2/2,by
  rw [← W.sum_quadratics]
  have cv (I : Finset (Fin (m+1))) : ConvexOn ℝ W.domain (∑ a ∈ I, (W.rankOneQuadratic (coordinateAxis a)).val) := by
    induction I using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact W.zeroEntry.property
    | insert j J hj ih => rw [Finset.sum_insert hj]; exact (W.rankOneQuadratic _).property.add ih
  exact cv _⟩

variable (i : Fin (m+2)) (B : Fin m → W.Entry)

theorem mixedHessianTensor_trace : (∑ j : Fin (m+1), W.mixedHessianTensor i B (coordinateAxis j) (coordinateAxis j)) =
    (W.mass i (Fin.cons W.isotropicQuadratic B)).toSignedMeasure := by
  simp_rw [W.mixedHessianTensor_diagonal i B,← W.mixedOperator_convex i B]
  rw [← map_sum]
  apply congrArg (W.mixedOperator i B)
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact W.sum_quadratics

theorem mixedHessianTensor_abs_le (v w : Space (m+1)) {A : Set (Space (m+1))} (ms : MeasurableSet A) :
    |W.mixedHessianTensor i B v w A| ≤ (W.mixedHessianTensor i B v v A + W.mixedHessianTensor i B w w A)/2 := by
  have a := W.mixedHessianTensor_pos i B (v+w) ms
  have b := W.mixedHessianTensor_pos i B (v-w) ms
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,_root_.add_apply,_root_.sub_apply,
    W.mixedHessianTensor_symm i B w v] at a b
  exact abs_le.mpr ⟨by linarith only [a],by linarith only [b]⟩

/-- Each coordinate signed measure is dominated on Borel sets by the
mixed mass of the isotropic quadratic. -/
theorem mixedHessianTensor_abs_le_trace (a b : Fin (m+1)) {A : Set (Space (m+1))} (ms : MeasurableSet A) :
    |W.mixedHessianTensor i B (coordinateAxis a) (coordinateAxis b) A| ≤
      (W.mass i (Fin.cons W.isotropicQuadratic B)).real A := by
  let d := fun j : Fin (m+1) => W.mixedHessianTensor i B (coordinateAxis j) (coordinateAxis j) A
  have le (j) : d j ≤ ∑ l, d l := Finset.single_le_sum (f:=d) (fun l _ => W.mixedHessianTensor_pos i B _ ms) (Finset.mem_univ j)
  have tr := congrArg (fun μ : SignedMeasure (Space (m+1)) => μ A) (W.mixedHessianTensor_trace i B)
  simp only [sum_apply,Measure.toSignedMeasure_apply_measurable ms] at tr
  have av : (d a+d b)/2 ≤ ∑ j, d j := by linarith only [le a,le b]
  exact (W.mixedHessianTensor_abs_le i B _ _ ms).trans (av.trans_eq tr)

end AFEquality.Extrusion.MixedChartWindow
