/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ContinuousBlockProjection

/-! Canonical centered support differences and the contraction of their ambient lifts. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set Filter Metric
open scoped Topology RealInnerProductSpace
variable {n d m : ℕ}

private theorem sphereLinear_mem (v : Space n) : sphereLinear n v ∈ differenceSpace n := by
  refine ⟨pointBody v,0,ContinuousMap.ext fun u => ?_⟩
  change ⟪u.val,v⟫ = h (pointBody v) u.val - h 0 u.val
  simp

/-- The support difference representing the canonically centered quotient class. -/
def centeredDifference (m : ℕ) : ShapeQuotient (m+1) →ₗ[ℝ] differenceSpace (m+2) :=
  (centeredClass m).codRestrict _ (by
    intro t
    obtain ⟨p,rfl⟩ := (LinearMap.ker (shapeTests (m+1))).mkQ_surjective t
    exact (differenceSpace _).sub_mem p.property (sphereLinear_mem (centeringVector _ p.val)))

@[simp] theorem centeredDifference_val (t : ShapeQuotient (m+1)) :
    (centeredDifference m t).val = centeredClass m t := rfl

@[simp] theorem centeredDifference_class (t : ShapeQuotient (m+1)) :
    (LinearMap.ker (shapeTests (m+1))).mkQ (centeredDifference m t) = t := by
  obtain ⟨p,rfl⟩ := (LinearMap.ker (shapeTests (m+1))).mkQ_surjective t
  apply (Submodule.Quotient.eq _).mpr
  apply (kernel_shapeTests _).mpr
  refine ⟨-(centeringVector (m+2) p.val),fun u => ?_⟩
  change (p.val u - ⟪u.val,centeringVector (m+2) p.val⟫) - p.val u = _
  rw [inner_neg_right]; abel

/-- Orthogonal homogeneous lift contracts the supremum norm on support differences. -/
theorem norm_intrinsicLift_le (S : Submodule ℝ (Space n)) (s : Module.finrank ℝ S = d)
    (p : differenceSpace d) : ‖(intrinsicLift S s p).val‖ ≤ ‖p.val‖ := by
  obtain ⟨P,Q,rep⟩ := p.property
  have ep : p = asDifference P Q := Subtype.ext rep
  apply ((intrinsicLift S s p).val.norm_le (norm_nonneg _)).mpr
  intro u
  let x := orthogonalCoordinates S s u.val
  have ev : (intrinsicLift S s p).val u = h P x - h Q x := by
    rw [ep,intrinsicLift_difference]
    change h (includeBody S s P) u.val - h (includeBody S s Q) u.val = _
    rw [h_includeBody,h_includeBody]
  rw [ev]
  by_cases hz : x = 0
  · have z (K : Body d) : h K 0 = 0 := by
      simpa only [zero_smul,zero_mul] using h_smul_normal K (0 : Space d) (le_refl (0:ℝ))
    simp [hz,z]
  let v := unitDirection x hz
  have rhs := congrArg (fun a : C(Sphere d,ℝ) => a v) rep
  change p.val v = h P (NormedSpace.normalize x)-h Q (NormedSpace.normalize x) at rhs
  have r : ‖x‖ * p.val v = h P x - h Q x := by
    rw [rhs,mul_sub,← h_smul_normal P _ (norm_nonneg x),← h_smul_normal Q _ (norm_nonneg x),
      NormedSpace.norm_smul_normalize]
  have nx : ‖x‖ ≤ 1 := by
    change ‖((stdOrthonormalBasis ℝ S).reindex (finCongr s)).repr (S.orthogonalProjectionOnto u.val)‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map]
    exact (S.norm_orthogonalProjectionOnto_apply_le u.val).trans_eq (mem_sphere_zero_iff_norm.mp u.property)
  rw [← r,norm_mul,Real.norm_of_nonneg (norm_nonneg _)]
  exact (mul_le_mul_of_nonneg_right nx (norm_nonneg _)).trans ((one_mul _).le.trans (p.val.norm_coe_le_norm v))

theorem intrinsicLift_continuous (S : Submodule ℝ (Space n)) (s : Module.finrank ℝ S = d) :
    Continuous (intrinsicLift S s) :=
  ((intrinsicLift S s).mkContinuous 1 (fun p => by simpa using norm_intrinsicLift_le S s p)).continuous

end AFEquality.SubspaceProduct
