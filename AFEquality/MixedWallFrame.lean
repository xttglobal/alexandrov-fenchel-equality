/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallPointContacts
import AFEquality.WallChordGeometryKink
import AFEquality.MixedWallRuled

/-! The planar disc and both singleton contacts for a mixed box
witness. The off-center section uses the Euclidean radius. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter Module Extrusion Extrusion.WallLeaf Extrusion.WallCut
open scoped Topology RealInnerProductSpace

theorem framed_contact_generated {W : MixedChartWindow 3} {g : W.Entry}
    (e : Space 3 ≃ᵃⁱ[ℝ] Space 3) (G : Kink (frameWindow W e) (frameEntry W e g))
    {p : Space 3 →L[ℝ] ℝ} (cut : contactSet (frameWindow W e).domain (frameEntry W e g).val G.mid =
      e ⁻¹' contactSet W.domain g.val p) {r : ℝ} (hr : 0<r)
    (domain : closedBall (0 : Space 3) r ⊆ W.domain)
    (env : EqOn g.val (boundaryEnvelope (sphere 0 r) g.val) (closedBall 0 r))
    {y : Space 2} (inside : e (plane y) ∈ ball 0 r) :
    let b := e.symm 0
    CircleGeneratedFlatInBall (projection b) (Real.sqrt (r^2-(b 0)^2)) G.flat := by
  let b := e.symm 0
  have ballEq : e ⁻¹' ball 0 r = ball b r := e.toIsometryEquiv.preimage_ball .. 
  have sphereEq : e ⁻¹' sphere 0 r = sphere b r := e.toIsometryEquiv.preimage_sphere ..
  have closedEq : e ⁻¹' closedBall 0 r = closedBall b r := e.toIsometryEquiv.preimage_closedBall ..
  apply G.disc_hypotheses_of_spatial_ball (closedEq ▸ preimage_mono domain) _ (y:=y)
    (ballEq ▸ inside)
  let C := contactSet W.domain g.val p
  have hull := convexHull_sphere_eq_closedBall (0 : Space 3) hr.le
  have hullGen := envelope_contact_subset_hull (isCompact_sphere 0 r) (hull ▸ domain)
    ((g.property.continuousOn W.isOpen).mono (sphere_subset_closedBall.trans domain)) (hull ▸ env) p
  rw [cut,← ballEq,← sphereEq]
  intro z hz
  have mem := hullGen ⟨hull.symm ▸ ball_subset_closedBall hz.2,hz.1⟩
  have im := mem_image_of_mem e.symm.toAffineEquiv.toAffineMap mem
  rw [AffineMap.image_convexHull] at im
  change e.symm (e z) ∈ convexHull ℝ (e.symm '' (sphere 0 r ∩ C)) at im
  rw [e.symm_apply_apply] at im
  exact convexHull_mono (by rintro _ ⟨w,hw,rfl⟩; exact ⟨by simpa using hw.2,by simpa using hw.1⟩) im

/-- Passing to the wall frame preserves compactness of the complete
intersection and the open neighborhood of the original witness. -/
theorem mixed_pair_in_frame (W : MixedChartWindow 3) (f : Fin 2 → W.Entry) (x : Space 3)
    (hx : x ∈ W.domain) (u : Sphere 3) (p : Fin 2 → Space 3 →L[ℝ] ℝ) {a : ℝ}
    (ap : 0<a) (h : Fin 2 → ℝ) (hp : ∀ j, 0<h j)
    (fiber : ∀ j, subgradOn W.domain (f j).val x =
      (fun t : ℝ => p j+t • (a • innerSL ℝ u.val)) '' Icc 0 (h j))
    {r : ℝ} :
    let e := wallPointFrame x u
    let N := a • innerSL ℝ u.val
    let C (j : Fin 2) := contactSet W.domain (f j).val (wallMiddleSlope (p j) N (h j))
    let G (j : Fin 2) := wallPointKink W (f j) x hx u (p j) ap (hp j) (fiber j)
    let L := (G 0).flat ∩ (G 1).flat
    IsCompact (C 0 ∩ C 1) → C 0 ∩ C 1 ⊆ ball 0 r →
    (∀ᶠ w : N.toLinearMap.ker in 𝓝 0, x+(w : Space 3) ∈ C 0 ∩ C 1) →
    IsCompact L ∧ L ⊆ (fun z => e (plane z)) ⁻¹' ball 0 r ∧ (0 : Space 2) ∈ interior L := by
  intro e N C G L comp inc near
  have cuts (j : Fin 2) : (G j).flat=(fun z => e (plane z)) ⁻¹' C j := by
    change plane ⁻¹' contactSet (frameWindow W e).domain (frameEntry W e (f j)).val (G j).mid = _
    rw [wallPointKink_contact W (f j) x hx u (p j) ap (hp j) (fiber j)]
    rfl
  have full : L=(fun z => e (plane z)) ⁻¹' (C 0 ∩ C 1) := by simp only [L,cuts,preimage_inter]
  rw [full]
  exact ⟨plane_embedding.isCompact_preimage (e.toHomeomorph.isClosedEmbedding.isCompact_preimage comp),
    preimage_mono inc,wallPointFrame_interior x u ap near⟩

end AFEquality.Parabolic
