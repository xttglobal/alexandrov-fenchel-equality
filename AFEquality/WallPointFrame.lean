/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CompactWallWitness
import AFEquality.FacetChart
import AFEquality.DimensionLift

/-! A common ambient orthonormal frame for the covector and both
middle-slope contacts of a box witness. Its origin is the witness itself. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Extrusion Extrusion.WallLeaf
open scoped Topology RealInnerProductSpace

def wallPointFrame (x : Space 3) (u : Sphere 3) : Space 3 ≃ᵃⁱ[ℝ] Space 3 :=
  (rotateNormal u).symm.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ x)

@[simp] theorem wallPointFrame_zero (x : Space 3) (u : Sphere 3) :
    wallPointFrame x u 0 = x := by simp [wallPointFrame]

theorem wallPointFrame_normal (x : Space 3) (u : Sphere 3) :
    (wallPointFrame x u).linearIsometryEquiv normal = u.val := by
  change (rotateNormal u).symm normal = u.val
  exact (rotateNormal u).symm_apply_eq.mpr (rotateNormal_self u).symm

/-- The range is exactly the wall plane in the original coordinates, even
when the supplied covector has arbitrary length. -/
theorem range_wallPointFrame (x : Space 3) (u : Sphere 3) {a : ℝ} (pos : 0<a) :
    LinearMap.range (wallTangent (wallPointFrame x u)) =
      (a • innerSL ℝ u.val).toLinearMap.ker := by
  ext y
  have proj : (rotateNormal u y) 0 = ⟪u.val,y⟫ := normalCoordinates_fst u y
  change (∃ z, (rotateNormal u).symm (plane z)=y) ↔ a*⟪u.val,y⟫=0
  rw [mul_eq_zero,or_iff_right pos.ne',← proj]
  constructor
  · rintro ⟨z,rfl⟩
    rw [LinearIsometryEquiv.apply_symm_apply]
    simp [plane,insertZero]
  · intro h
    exact ⟨projection (rotateNormal u y),(rotateNormal u).symm_apply_eq.mpr
      (insert_drop_of_zero 0 _ h)⟩

/-- Pull the planar neighbourhood of the witness back to an ordinary
open neighbourhood in the coordinates used for its stress. -/
theorem wallPointFrame_interior (x : Space 3) (u : Sphere 3) {a : ℝ} (pos : 0<a)
    {S : Set (Space 3)}
    (near : ∀ᶠ v : (a • innerSL ℝ u.val).toLinearMap.ker in 𝓝 0, x+(v : Space 3) ∈ S) :
    (0 : Space 2) ∈ interior ((fun z => wallPointFrame x u (plane z)) ⁻¹' S) := by
  let e := wallPointFrame x u
  let K := (a • innerSL ℝ u.val).toLinearMap.ker
  have within : LinearMap.range (wallTangent e) ≤ K := (range_wallPointFrame x u pos).le
  let L : Space 2 →ₗ[ℝ] K := (wallTangent e).codRestrict K (fun y =>
    within (LinearMap.mem_range_self _ y))
  have at0 : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous_of_finiteDimensional.tendsto 0
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [at0 near] with z hz
  change x+wallTangent e z ∈ S at hz
  change e (plane z) ∈ S
  have eq := plane_as_tangent e z
  rw [show e 0=x from wallPointFrame_zero x u] at eq
  exact eq ▸ hz

end AFEquality.Parabolic
