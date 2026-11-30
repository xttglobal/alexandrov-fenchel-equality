/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolarPairAnnihilationCalibration
import AFEquality.HessianCalculus

/-! Mixed masses with two rank-one quadratic entries recover the full
distributional Hessian of a convex function in a three-dimensional chart. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set MeasureTheory Matrix WallEdge PolarPair
open scoped ContDiff

private theorem coordinate_cross (a b : Fin 3) :
    ∃ u v : Space 3, cross u v = Pi.single a 1 + Pi.single b 1 := by
  have spare : ∀ a b : Fin 3, ∃ k : Fin 3, k≠a ∧ k≠b := by decide
  obtain ⟨k,ka,kb⟩ := spare a b
  let w : Vec 3 := Pi.single a 1 + Pi.single b 1
  let e : Vec 3 := Pi.single k 1
  refine ⟨WithLp.toLp 2 e,WithLp.toLp 2 (w ⨯₃ e),?_⟩
  change e ⨯₃ (w ⨯₃ e) = w
  rw [cross_cross_eq_smul_sub_smul']
  simp [w,e,ka,kb]

private theorem test_component {ζ : Space 3 → ℝ} (smooth : ContDiff ℝ ∞ ζ)
    (a b : Fin 3) (x : Space 3) :
    component (actualHessian ζ) a b x = partialD a (partialD b ζ) x := by
  exact (fderiv_direction ζ (smooth.of_le (by decide)) x (axis a) (axis b)).symm

private def testedPartials (f ζ : Space 3 → ℝ) : Mat 3 :=
  fun a b => ∫ x, f x * partialD a (partialD b ζ) x

private theorem mass_test (W : MixedChartWindow 3) (i : Fin 4) (f : W.Entry)
    {O : Set (Space 3)} (sub : O⊆interior W.region) (u v : Space 3)
    (ζ : Space 3 → ℝ) (test : TestOn O ζ) :
    (∫ x, ζ x ∂W.mass i (Fin.cons f (Fin.cons (W.rankOneQuadratic u) (fun _ => W.rankOneQuadratic v)))) =
      (cross u v ⬝ᵥ testedPartials f.val ζ *ᵥ cross u v) / 6 := by
  rw [W.mixed_monge_ampere_integration_by_parts i _ f ζ (test.1.of_le (by decide))
    test.2.1 (test.2.2.trans sub)]
  simp only [mulVec,dotProduct,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [coefficient,quadratic_stress,VectorMeasure.integral_smul_vectorMeasure,scalar_signed_integral]
  have probe (k : Fin 3) : triple (coordinateAxis k) u v = cross u v k := by
    simp [triple,coordinateAxis,dotProduct]
  simp_rw [probe,test_component test.1]
  have restrict : (∫ x in interior W.region, f.val x * partialD a (partialD b ζ) x) = testedPartials f.val ζ a b := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
      fun h => hx (sub (((test.partialD b).partialD a).2.2 h)))
  change (cross u v a * cross u v b/6) * (∫ x in interior W.region, _) = _
  rw [restrict]
  ring

/-- The distributional Hessian on the interior of a chart is a
matrix of finite signed measures. The construction also works on every
subset of the interior by testing with functions supported there. -/
theorem exists_hessianOn (W : MixedChartWindow 3) (i : Fin 4) (f : W.Entry)
    {O : Set (Space 3)} (sub : O ⊆ interior W.region) :
    ∃ H : Tensor 3, IsHessianOn H f.val O := by
  classical
  choose u v huv using coordinate_cross
  let M (a b : Fin 3) := (W.mass i (Fin.cons f (Fin.cons (W.rankOneQuadratic (u a b))
    (fun _ => W.rankOneQuadratic (v a b))))).toSignedMeasure
  refine ⟨fun a b => (3:ℝ) • (M a b - (1/4:ℝ) • M a a - (1/4:ℝ) • M b b),?_⟩
  intro a b ζ test
  let D := testedPartials f.val ζ
  have eval (j k : Fin 3) : (∫ᵛ x, ζ x ∂•(M j k)) =
      (D j j + D k j + (D j k + D k k))/6 := by
    dsimp only [M]
    rw [scalar_signed_integral,mass_test W i f sub _ _ ζ test,huv]
    simp only [mulVec_add,add_dotProduct,dotProduct_add,mulVec_single_one,single_one_dotProduct,col_apply,D]
  have sym : D b a = D a b := by simp only [D,testedPartials,partialD_comm test.1 b a]
  have integ (s : SignedMeasure (Space 3)) : s.Integrable ζ := by
    letI := WallEdge.variation_finite s
    exact test.1.continuous.integrable_of_hasCompactSupport test.2.1
  simp only [VectorMeasure.integral_smul_vectorMeasure,
    VectorMeasure.integral_sub_vectorMeasure (integ _) (integ _),smul_eq_mul,eval]
  change _ = D a b
  rw [sym]
  ring

end AFEquality.Extrusion.MixedChartWindow
