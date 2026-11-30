/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolarPairAnnihilationCalibration
import AFEquality.TraceOperator
import AFEquality.PolarPairAnnihilationDensity

/-! Interior signed measure identities extend the Hessian calibration from
Schwartz test functions to continuous coefficient fields. -/

noncomputable section
namespace AFEquality.Extrusion.PolarPair
open Set MeasureTheory MixedChartWindow WallEdge
open scoped ContDiff

def directionalMeasure (H : Tensor 3) (u v : Vec 3) : SignedMeasure (Space 3) :=
  ∑ a, ∑ b, (u a * v b / 6) • H a b

theorem directional_integral (H : Tensor 3) (u v : Vec 3) {ζ : Space 3 → ℝ}
    (ct : Continuous ζ) (cs : HasCompactSupport ζ) :
    (∫ᵛ x, ζ x ∂•(directionalMeasure H u v)) =
      ∑ a, ∑ b, (u a * v b / 6) * ∫ᵛ x, ζ x ∂•(H a b) := by
  simp only [directionalMeasure,
    VectorMeasure.integral_finsetSum_vectorMeasure (fun _ _ => signed_integrable_test _ ct cs),
    VectorMeasure.integral_smul_vectorMeasure]
  rfl

variable (W : MixedChartWindow 3) (i : Fin 4)

theorem directional_calibration_continuous (f : W.Entry) {O : Set (Space 3)} (op : IsOpen O)
    (sub : O ⊆ interior W.region) (H : Tensor 3) (hess : IsHessianOn H f.val O)
    (u v : Space 3) {ζ : Space 3 → ℝ} (ct : Continuous ζ) (cs : HasCompactSupport ζ)
    (inside : tsupport ζ ⊆ O) :
    (∫ x, ζ x ∂W.mass i (Fin.cons f (Fin.cons (W.rankOneQuadratic u)
      (fun _ => W.rankOneQuadratic v)))) =
      ∑ a, ∑ b, (cross u v a * cross u v b/6) * ∫ᵛ x, ζ x ∂•(H a b) := by
  rw [← scalar_signed_integral,← directional_integral _ _ _ ct cs]
  refine continuous_test_of_smooth op _ _ (fun ψ hp => ?_) inside
  rw [scalar_signed_integral,directional_integral _ _ _ hp.1.continuous hp.2.1]
  exact directional_calibration W i f sub H hess u v ψ hp

/-- In the smooth slot one may read the mixed measure by contracting
the ordinary Hessian with the background coefficient measures. -/
theorem smooth_slot (B : Fin 2 → W.Entry) (g : W.Entry) (smooth : ContDiff ℝ 2 g.val)
    {ζ : Space 3 → ℝ} (ct : Continuous ζ) (cs : HasCompactSupport ζ)
    (inside : tsupport ζ ⊆ interior W.region) :
    (∫ x, ζ x ∂W.mass i (Fin.cons g B)) =
      ∑ a, ∑ b, ∫ᵛ x, ζ x * component (actualHessian g.val) a b x ∂•(W.coefficient i B a b) := by
  let K := tsupport ζ
  let A := actualHessian g.val
  have ms : MeasurableSet K := (isClosed_tsupport _).measurableSet
  have hA := actualHessian_continuous smooth
  have equal : (W.mixedOperator i B (W.ofEntry g)).restrict K = (W.hessianDensity i B A).restrict K := by
    ext D md
    rw [VectorMeasure.restrict_apply _ ms md,VectorMeasure.restrict_apply _ ms md]
    exact W.mixedOperator_eq_hessianDensity_on i B _ smooth cs inside (md.inter ms) inter_subset_right
  have int (m : SignedMeasure (Space 3)) := signed_integrable_test m ct cs
  have valueEq (m : SignedMeasure (Space 3)) : (∫ᵛ x in K, ζ x ∂•m) = ∫ᵛ x, ζ x ∂•m :=
    VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero ms
      (fun x hx => image_eq_zero_of_notMem_tsupport hx)
  have he := congrArg (fun m : SignedMeasure (Space 3) => ∫ᵛ x, ζ x ∂•m) equal
  change (∫ᵛ x in K, ζ x ∂•_) = ∫ᵛ x in K, ζ x ∂•_ at he
  rw [valueEq,valueEq,W.mixedOperator_convex,scalar_signed_integral] at he
  rw [he]
  have bound : BoundedBorel ζ := by
    have h := BoundedBorel.compact_indicator cs ct
    have agree : K.indicator ζ = ζ := funext fun x => by
      by_cases hx : x ∈ K
      · exact indicator_of_mem hx ζ
      · simp [hx,image_eq_zero_of_notMem_tsupport (show x ∉ tsupport ζ from hx)]
    exact agree ▸ h
  simp only [hessianDensity,VectorMeasure.integral_finsetSum_vectorMeasure (fun _ _ => int _)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have bA : BoundedBorel (W.boundedComponent A a b) :=
    BoundedBorel.compact_indicator W.compact (component_continuous hA a b)
  rw [weightedCoefficient,scalar_density_integral (W.coefficient i B a b) (W.boundedComponent A a b) ζ bA bound]
  congr 1
  funext x
  by_cases hx : x ∈ W.region
  · simp [boundedComponent,hx,A]
  · have hζ : ζ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (interior_subset (inside h)))
    simp [hζ]

end AFEquality.Extrusion.PolarPair
