/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallFrameBoundary
import AFEquality.MixedWallFrame
import AFEquality.MixedWallVessel
import AFEquality.WallCutDisc
import AFEquality.WallCutBoundary

/-! Boundary secants for the common contact. This conclusion
precedes confinement of the two flats to the open ball. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter MeasureTheory Extrusion Extrusion.WallLeaf Extrusion.WallCut Extrusion.MixedChartWindow
open scoped Topology RealInnerProductSpace

theorem wall_base_mem {x : Space 3} (u : Sphere 3) {r : ℝ}
    (hx : x ∈ ball 0 r) : plane (0 : Space 2) ∈
      (wallPointFrame x u) ⁻¹' ball (0 : Space 3) r := by
  rw [mem_preimage,map_zero,wallPointFrame_zero]
  exact hx

theorem wall_section_disc (e : Space 3 ≃ᵃⁱ[ℝ] Space 3) {r : ℝ}
    (base : plane (0 : Space 2) ∈ e ⁻¹' ball (0 : Space 3) r) :
    (wallInclusion e) ⁻¹' ball (0 : Space 3) r =
      ball (projection (e.symm 0)) (Real.sqrt (r^2-((e.symm 0) 0)^2)) := by
  let b := e.symm 0
  have eq : e ⁻¹' ball (0 : Space 3) r=ball b r := e.toIsometryEquiv.preimage_ball ..
  change plane ⁻¹' (e ⁻¹' ball (0 : Space 3) r) = _
  rw [eq]
  exact (wall_ball_section (eq ▸ base)).2.1

set_option maxHeartbeats 1000000 in
theorem physical_wall_boundary (W : MixedChartWindow 3) (f : Fin 2 → W.Entry) (g : W.Entry)
    (x : Space 3) (u : Sphere 3) (p : Fin 2 → Space 3 →L[ℝ] ℝ) {a r : ℝ}
    (ap : 0<a) (rp : 0<r) (h : Fin 2 → ℝ) (hp : ∀ j, 0<h j)
    (region : ball (0 : Space 3) r ⊆ interior W.region)
    (room : closedBall (0 : Space 3) r ⊆ W.domain) (xb : x ∈ ball 0 r)
    (env : ∀ j, EqOn (f j).val (boundaryEnvelope (sphere 0 r) (f j).val) (closedBall 0 r))
    (fiber : ∀ j, subgradOn W.domain (f j).val x =
      (fun t : ℝ => p j+t • (a • innerSL ℝ u.val)) '' Icc 0 (h j)) :
    let N := a • innerSL ℝ u.val
    let S (j : Fin 2) := clippedWallContact W.domain (f j).val (p j) N (h j) r
    let flux (j k : Fin 2) := ColumnDivergenceFree (ball 0 r)
      (cutTensor (fun v w => W.mixedHessianTensor 0 (Fin.cons (f k) (fun _ => g)) v w)
        (slopeHit W.domain (f j).val {wallMiddleSlope (p j) N (h j)}))
    affineSpan ℝ (S 0 ∩ S 1) = AffineSubspace.mk' x N.toLinearMap.ker →
    (∀ᶠ w : N.toLinearMap.ker in 𝓝 0, x+(w : Space 3) ∈ S 0 ∩ S 1) →
    flux 0 1 → flux 1 0 →
    ∀ v w, segment ℝ v w ⊆ intrinsicFrontier ℝ (S 0 ∩ S 1) ∩ ball 0 r →
      g.val (chord (1/2) v w)=(g.val v+g.val w)/2 := by
  intro N S flux span near df dg
  let e := wallPointFrame x u
  let i := wallInclusion e
  let A := frameWindow W e
  let v := frameEntry W e g
  have xd := room (ball_subset_closedBall xb)
  let G (j : Fin 2) := wallPointKink W (f j) x xd u (p j) ap (hp j) (fiber j)
  let L := (G 0).flat ∩ (G 1).flat
  have cut (j : Fin 2) := wallPointKink_contact W (f j) x xd u (p j) ap (hp j) (fiber j)
  have clipOne (j : Fin 2) : (G j).flat ∩ i ⁻¹' closedBall 0 r = i ⁻¹' S j :=
    wallPointKink_clipped W (f j) x xd u (p j) ap (hp j) (fiber j) r
  have clip : i ⁻¹' (S 0 ∩ S 1) = L ∩ i ⁻¹' closedBall 0 r := by
    rw [preimage_inter,← clipOne 0,← clipOne 1]
    ext; simp only [L,mem_inter_iff]; tauto
  have incl : S 0 ∩ S 1 ⊆ range i := by
    rw [show range i = _ from wallInclusion_range x u ap,← span]
    exact subset_affineSpan _ _
  have here : i 0=x := by change e (plane 0)=x; simp [e]
  let D := e ⁻¹' ball (0 : Space 3) r
  let b := e.symm 0
  let R := Real.sqrt (r^2-(b 0)^2)
  let Δ := ball (projection b) R
  have xD : plane (0 : Space 2) ∈ D := wall_base_mem u xb
  have sec : i ⁻¹' ball 0 r=Δ := wall_section_disc e xD
  have pd : plane '' Δ ⊆ D := image_subset_iff.mpr sec.ge
  have rd : D ⊆ interior A.region := interior_maximal (preimage_mono (region.trans interior_subset))
    (isOpen_ball.preimage e.continuous)
  have hit : (plane ⁻¹' A.region).Nonempty := ⟨0,show plane 0 ∈ A.region from interior_subset (rd xD)⟩
  have reg : Δ ⊆ interior (sectionWindow A hit).region := interior_maximal
    (fun y hy => show plane y ∈ A.region from interior_subset (rd (pd (mem_image_of_mem _ hy)))) isOpen_ball
  have geom (j : Fin 2) : CircleGeneratedFlatInBall (projection b) R (G j).flat :=
    framed_contact_generated e (G j) (cut j) rp room (env j) (y:=0) (here ▸ xb)
  have intClip : (0 : Space 2) ∈ interior (i ⁻¹' (S 0 ∩ S 1)) := wallPointFrame_interior x u ap near
  have inL : (0 : Space 2) ∈ interior L := interior_mono (clip ▸ inter_subset_left) intClip
  have inΔ : (0 : Space 2) ∈ Δ := sec ▸ (show i 0 ∈ ball 0 r from here ▸ xb)
  have full : (interior (L ∩ Δ)).Nonempty :=
    ⟨0,by rw [interior_inter,isOpen_ball.interior_eq]; exact ⟨inL,inΔ⟩⟩
  have div := wall_divergence_on_disc A hit _ _ v (G 0) (G 1) (isOpen_ball.preimage e.continuous)
    rd pd (geom 0) (geom 1) full (framed_vessel_divergence W e (f 0) (f 1) g (G 0) _ (cut 0) df)
    (framed_vessel_divergence W e (f 1) (f 0) g (G 1) _ (cut 1) dg)
  apply wall_boundary_midpoint_transport i g.val incl clip
  intro y z edge
  apply wall_boundary_affinity A hit v (geom 0) (geom 1) full
    ((G 0).measurable_flat.inter (G 1).measurable_flat) reg div
  exact edge.trans (inter_subset_inter Subset.rfl sec.le)

end AFEquality.Parabolic
