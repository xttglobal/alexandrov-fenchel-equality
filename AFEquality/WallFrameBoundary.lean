/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallBallWindow

/-! Pull intrinsic boundary segments of the two clipped contacts back
to the boundary of the planar stress cut, inside the ambient open ball. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Extrusion Extrusion.WallLeaf
open scoped RealInnerProductSpace

def wallInclusion (e : Space 3 ≃ᵃⁱ[ℝ] Space 3) : Space 2 →ᵃⁱ[ℝ] Space 3 :=
  let i : Space 2 →ₗᵢ[ℝ] Space 3 := ⟨plane,norm_insertZero 0⟩
  e.toAffineIsometry.comp i.toAffineIsometry

theorem wallInclusion_range (x : Space 3) (u : Sphere 3) {a : ℝ} (ha : 0<a) :
    range (wallInclusion (wallPointFrame x u)) =
      (AffineSubspace.mk' x (a • innerSL ℝ u.val).toLinearMap.ker : Set (Space 3)) := by
  let e := wallPointFrame x u
  ext y
  change (∃ z, e (plane z) = y) ↔ y ∈ AffineSubspace.mk' x (a • innerSL ℝ u.val).toLinearMap.ker
  rw [AffineSubspace.mem_mk',← range_wallPointFrame x u ha]
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨z,?_⟩
    change wallTangent e z = e (plane z)-x
    rw [← plane_as_tangent,show e 0 = x from wallPointFrame_zero x u]
    abel
  · rintro ⟨z,h⟩
    refine ⟨z,?_⟩
    rw [← plane_as_tangent,show e 0 = x from wallPointFrame_zero x u]
    change wallTangent e z = y-x at h
    rw [h]
    abel

theorem wall_boundary_midpoint_transport (i : Space 2 →ᵃⁱ[ℝ] Space 3)
    (f : Space 3 → ℝ) {L : Set (Space 2)} {S : Set (Space 3)} {R : ℝ}
    (within : S ⊆ range i) (clip : i ⁻¹' S = L ∩ i ⁻¹' closedBall 0 R)
    (aff : ∀ v w : Space 2, segment ℝ v w ⊆ frontier L ∩ i ⁻¹' ball 0 R →
      ∀ t ∈ Icc (0:ℝ) 1, f (i (AffineMap.lineMap v w t)) = (1-t)*f (i v)+t*f (i w)) :
    ∀ a b : Space 3, segment ℝ a b ⊆ intrinsicFrontier ℝ S ∩ ball 0 R →
      f (chord (1/2) a b) = (f a+f b)/2 := by
  let K := L ∩ i ⁻¹' closedBall 0 R
  have im : i '' K = S := by
    change i '' (L ∩ i ⁻¹' closedBall 0 R) = S
    rw [← clip]
    exact image_preimage_eq_of_subset within
  have boundary : intrinsicFrontier ℝ S = i '' intrinsicFrontier ℝ K := by
    rw [← im,i.intrinsicFrontier_image]
  intro a b edge
  obtain ⟨v,_,rfl⟩ := boundary ▸ (edge (left_mem_segment ℝ a b)).1
  obtain ⟨w,_,rfl⟩ := boundary ▸ (edge (right_mem_segment ℝ (i v) b)).1
  have sec : segment ℝ v w ⊆ frontier L ∩ i ⁻¹' ball 0 R := by
    intro z hz
    have mapped := mem_image_of_mem i.toAffineMap hz
    rw [image_segment] at mapped
    obtain ⟨fr,inside⟩ := edge mapped
    obtain ⟨y,fy,eq⟩ := boundary ▸ fr
    have inK : z ∈ frontier K := i.injective eq ▸ intrinsicFrontier_subset_frontier fy
    have inter := frontier_inter_subset L (i ⁻¹' closedBall 0 R) inK
    refine ⟨inter.elim (·.1) (fun h => False.elim (h.2.2 ?_)),inside⟩
    exact interior_maximal (preimage_mono ball_subset_closedBall) (isOpen_ball.preimage i.continuous) inside
  have half := aff v w sec (1/2) (by norm_num)
  have map : i (AffineMap.lineMap v w (1/2:ℝ)) = AffineMap.lineMap (i v) (i w) (1/2:ℝ) :=
    i.toAffineMap.apply_lineMap _ _ _
  rw [map] at half
  simpa only [AffineMap.lineMap_apply_module,show 1-(1/2:ℝ)=1/2 by norm_num,chord] using (by
    linarith only [half] : f (AffineMap.lineMap (i v) (i w) (1/2:ℝ)) = (f (i v)+f (i w))/2)

end AFEquality.Parabolic
