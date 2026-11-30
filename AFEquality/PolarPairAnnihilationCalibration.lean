/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolarPairAnnihilationQuadratic
import AFEquality.LocalMongeAmpereIBP
import AFEquality.WallLeafPlanar
import AFEquality.WallEdgeTensor

/-! Calibrating a three-dimensional chart containing one arbitrary convex
potential and two rank-one quadratics against its distributional Hessian. -/

noncomputable section
namespace AFEquality.Extrusion.PolarPair
open Set MeasureTheory Matrix MixedChartWindow WallEdge
open scoped ContDiff NNReal
variable (W : MixedChartWindow 3) (i : Fin 4)

def chartVolume := volume.restrict (interior W.region)

instance : IsFiniteMeasure (chartVolume W) :=
  ⟨by rw [chartVolume,Measure.restrict_apply_univ]
      exact (measure_mono interior_subset).trans_lt W.compact.measure_lt_top⟩

def cross (u v : Space 3) : Vec 3 := (fun j => u j) ⨯₃ (fun j => v j)

def triple (k u v : Space 3) : ℝ := (fun j => k j) ⬝ᵥ cross u v

theorem quadratic_mass (u v k : Space 3) :
    W.mass i (Fin.cons (W.rankOneQuadratic k) (Fin.cons (W.rankOneQuadratic u)
      (fun _ => W.rankOneQuadratic v))) =
      (Real.toNNReal (triple k u v ^ 2 / 6)) • chartVolume W := by
  let F : Fin 3 → Space 3 := ![k,u,v]
  have val : Matrix.det (fun j t => F j t) = triple k u v := by
    rw [triple,cross,triple_product_eq_det]
    congr 1
    ext a b
    fin_cases a <;> rfl
  have family : (fun j => W.rankOneQuadratic (F j)) =
      Fin.cons (W.rankOneQuadratic k) (Fin.cons (W.rankOneQuadratic u)
      (fun _ : Fin 1 => W.rankOneQuadratic v)) := by
    funext j; fin_cases j <;> rfl
  have eq (U : Set (Space 3)) (ho : IsOpen U) :
      W.mass i (fun j => W.rankOneQuadratic (F j)) U =
        ((Real.toNNReal (triple k u v ^ 2 / 6)) • chartVolume W) U := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (W.mass i _).real U = (_ : Measure _).real U
    rw [three_quadratics W i F ho,val,measureReal_nnreal_smul_apply,
      Real.coe_toNNReal _ (by positivity),chartVolume,measureReal_restrict_apply ho.measurableSet]
  rw [← family]
  exact ext_of_generate_finite _ BorelSpace.measurable_eq isPiSystem_isOpen eq (eq _ isOpen_univ)

theorem quadratic_stress (u v p q : Space 3) :
    W.mixedHessianTensor i (Fin.cons (W.rankOneQuadratic u) (fun _ => W.rankOneQuadratic v)) p q =
      (triple p u v * triple q u v / 6) • (chartVolume W).toSignedMeasure := by
  let T := W.mixedHessianTensor i (Fin.cons (W.rankOneQuadratic u) (fun _ => W.rankOneQuadratic v))
  ext D ms
  have diag (k : Space 3) : T k k D = triple k u v ^ 2 / 6 * (chartVolume W).real D := by
    change W.mixedHessianTensor i _ k k D = _
    rw [W.mixedHessianTensor_diagonal,Measure.toSignedMeasure_apply_measurable ms]
    change (W.mass i _).real D = _
    rw [quadratic_mass W i,measureReal_nnreal_smul_apply,Real.coe_toNNReal _ (by positivity)]
  have sum := diag (p+q)
  have sym : T q p = T p q := W.mixedHessianTensor_symm i _ q p
  have add : triple (p+q) u v = triple p u v + triple q u v := by
    change ((fun j => p j) + fun j => q j) ⬝ᵥ _ = _
    exact add_dotProduct ..
  simp only [map_add,LinearMap.add_apply,_root_.add_apply,add,sym] at sum
  change T p q D = _ * (chartVolume W).toSignedMeasure D
  have eval := Measure.toSignedMeasure_apply_measurable (μ := chartVolume W) ms
  rw [eval]
  linarith only [sum,diag p,diag q]

private theorem partial_component {f : Space 3 → ℝ} (cf : ContDiff ℝ ∞ f) (a b : Fin 3) (x : Space 3) :
    component (actualHessian f) a b x = partialD a (partialD b f) x := by
  have d := (cf.fderiv_right (by simp : ∞+1 ≤ ∞)).differentiable (by simp)
  unfold partialD
  rw [fderiv_clm_apply (d x) (differentiableAt_const (axis b))]
  simp [component,actualHessian,axis,coordinateAxis]

/-- The mass `H(f,q_u,q_v)` tests the distributional second derivative
of `f` in the direction `u × v`, with normalization `1/6`. -/
theorem directional_distribution (f : W.Entry) (u v : Space 3)
    (ζ : Space 3 → ℝ) (test : TestOn (interior W.region) ζ) :
    (∫ x, ζ x ∂W.mass i (Fin.cons f (Fin.cons (W.rankOneQuadratic u)
      (fun _ => W.rankOneQuadratic v)))) =
      ∑ a, ∑ b, (cross u v a * cross u v b/6) * ∫ x, f.val x * partialD a (partialD b ζ) x := by
  rw [W.mixed_monge_ampere_integration_by_parts i _ f ζ (test.1.of_le (by decide))
    test.2.1 test.2.2]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [coefficient,quadratic_stress,VectorMeasure.integral_smul_vectorMeasure,scalar_signed_integral]
  have axis_triple (k : Fin 3) : triple (coordinateAxis k) u v = cross u v k := by
    simp [triple,coordinateAxis,dotProduct,EuclideanSpace.single_apply,Pi.single_apply]
  simp_rw [axis_triple,partial_component test.1]
  congr 1
  change (∫ x in interior W.region, _) = _
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
    fun h => hx (((test.partialD b).partialD a).2.2 h))

theorem directional_calibration (f : W.Entry) {O : Set (Space 3)} (sub : O ⊆ interior W.region)
    (H : Tensor 3) (hess : IsHessianOn H f.val O) (u v : Space 3)
    (ζ : Space 3 → ℝ) (test : TestOn O ζ) :
    (∫ x, ζ x ∂W.mass i (Fin.cons f (Fin.cons (W.rankOneQuadratic u)
      (fun _ => W.rankOneQuadratic v)))) =
      ∑ a, ∑ b, (cross u v a * cross u v b/6) * ∫ᵛ x, ζ x ∂•(H a b) := by
  simp_rw [fun a b => hess a b ζ test]
  exact directional_distribution W i f u v ζ ⟨test.1,test.2.1,test.2.2.trans sub⟩

end AFEquality.Extrusion.PolarPair
