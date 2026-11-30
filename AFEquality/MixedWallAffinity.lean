/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MixedWallFrame
import AFEquality.MixedWallVessel
import AFEquality.WallCutDisc
import AFEquality.CompactWallAffinity
import AFEquality.PhysicalWallBoundary

/-! Affinity of the third entry on the complete confined common
contact. Both divergence hypotheses are on the separate singleton cuts. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter MeasureTheory Extrusion Extrusion.WallLeaf Extrusion.WallCut Extrusion.MixedChartWindow
open scoped Topology RealInnerProductSpace

private theorem affine_disc (W : MixedChartWindow 3) (hit : (plane ⁻¹' W.region).Nonempty)
    (f g u : W.Entry) (F : Kink W f) (G : Kink W g) {D : Set (Space 3)} {c : Space 2} {R : ℝ}
    (od : IsOpen D) (inside : D ⊆ interior W.region) (pd : plane '' ball c R ⊆ D)
    (fg : CircleGeneratedFlatInBall c R F.flat) (gg : CircleGeneratedFlatInBall c R G.flat)
    (comp : IsCompact (F.flat ∩ G.flat)) (sub : F.flat ∩ G.flat ⊆ ball c R)
    (full : (interior (F.flat ∩ G.flat)).Nonempty)
    (df : ColumnDivergenceFree D (vessel W g u F.flat))
    (dg : ColumnDivergenceFree D (vessel W f u G.flat)) :
    ∃ p : Space 2 →L[ℝ] ℝ, ∃ b : ℝ, ∀ z ∈ F.flat ∩ G.flat, u.val (plane z)=p z+b := by
  let L := F.flat ∩ G.flat
  let V := sectionWindow W hit
  let U := sectionEntry W hit u
  have div := wall_divergence_on_disc W hit f g u F G od inside pd fg gg
    (by rwa [inter_eq_left.mpr sub]) df dg
  have reg : ball c R ⊆ interior V.region := interior_maximal
    (fun y hy => show plane y ∈ W.region from interior_subset (inside (pd (mem_image_of_mem _ hy)))) isOpen_ball
  have small : ColumnDivergenceFree (ball c R) (cutTensor (fun v w =>
      V.mixedHessianTensor 0 (fun _ : Fin 1 => U) v w) L) := by
    intro φ sm cm supp j
    have act := div φ sm cm supp j
    simp only [wallStress,VectorMeasure.integral_smul_vectorMeasure,smul_eq_mul,← Finset.mul_sum] at act
    exact (mul_eq_zero.mp act).resolve_left (by norm_num)
  exact WallStress.compact_wall_affine V 0 U isOpen_ball comp (fg.convex.inter gg.convex) full sub
    (sub.trans reg) small

set_option maxHeartbeats 600000 in
theorem affine_confined_kinks (W : MixedChartWindow 3) (f : Fin 2 → W.Entry) (g : W.Entry)
    (x : Space 3) (u : Sphere 3) (p : Fin 2 → Space 3 →L[ℝ] ℝ) {a r : ℝ}
    (ap : 0<a) (rp : 0<r) (h : Fin 2 → ℝ) (hp : ∀ j, 0<h j)
    (region : ball (0 : Space 3) r ⊆ interior W.region)
    (room : closedBall (0 : Space 3) r ⊆ W.domain) (xb : x ∈ ball 0 r)
    (env : ∀ j, EqOn (f j).val (boundaryEnvelope (sphere 0 r) (f j).val) (closedBall 0 r))
    (fiber : ∀ j, subgradOn W.domain (f j).val x =
      (fun t : ℝ => p j+t • (a • innerSL ℝ u.val)) '' Icc 0 (h j)) :
    let e := wallPointFrame x u
    let N := a • innerSL ℝ u.val
    let mid (j : Fin 2) := wallMiddleSlope (p j) N (h j)
    let C (j : Fin 2) := contactSet W.domain (f j).val (mid j)
    let L := (fun z => e (plane z)) ⁻¹' (C 0 ∩ C 1)
    let flux (j k : Fin 2) := ColumnDivergenceFree (ball 0 r)
      (cutTensor (fun v w => W.mixedHessianTensor 0 (Fin.cons (f k) (fun _ => g)) v w)
        (slopeHit W.domain (f j).val {mid j}))
    IsCompact (C 0 ∩ C 1) → C 0 ∩ C 1 ⊆ ball 0 r →
    (∀ᶠ w : N.toLinearMap.ker in 𝓝 0, x+(w : Space 3) ∈ C 0 ∩ C 1) →
    flux 0 1 → flux 1 0 →
    (0 : Space 2) ∈ interior L ∧
      ∃ l : Space 2 →L[ℝ] ℝ, ∃ b : ℝ, ∀ y ∈ L, g.val (e (plane y))=l y+b := by
  intro e N mid C L flux comp contained near df dg
  let A := frameWindow W e
  let v := frameEntry W e g
  have xd := room (ball_subset_closedBall xb)
  let G (j : Fin 2) := wallPointKink W (f j) x xd u (p j) ap (hp j) (fiber j)
  have cut (j : Fin 2) : contactSet A.domain (frameEntry W e (f j)).val (G j).mid=e ⁻¹' C j :=
    wallPointKink_contact W (f j) x xd u (p j) ap (hp j) (fiber j)
  have realL : (G 0).flat ∩ (G 1).flat=L := by
    change (plane ⁻¹' contactSet _ _ _) ∩ (plane ⁻¹' contactSet _ _ _)=_
    rw [cut 0,cut 1]
    rfl
  have props := mixed_pair_in_frame W f x xd u p ap h hp fiber comp contained near
  have cl : IsCompact ((G 0).flat ∩ (G 1).flat) := props.1
  have sub : (G 0).flat ∩ (G 1).flat ⊆ (fun z => e (plane z)) ⁻¹' ball 0 r := props.2.1
  have zero : (0 : Space 2) ∈ interior ((G 0).flat ∩ (G 1).flat) := props.2.2
  let D := e ⁻¹' ball (0 : Space 3) r
  let b := e.symm 0
  let R := Real.sqrt (r^2-(b 0)^2)
  let Δ := ball (projection b) R
  have xD : plane (0 : Space 2) ∈ D := wall_base_mem u xb
  have sec : plane ⁻¹' D=Δ := wall_section_disc e xD
  have pd : plane '' Δ ⊆ D := image_subset_iff.mpr sec.ge
  have rd : D ⊆ interior A.region := interior_maximal (fun z hz => show e z ∈ W.region from interior_subset (region hz))
    (isOpen_ball.preimage e.continuous)
  have hit : (plane ⁻¹' A.region).Nonempty := ⟨0,show plane 0 ∈ A.region from interior_subset (rd xD)⟩
  have geom (j : Fin 2) : CircleGeneratedFlatInBall (projection b) R (G j).flat :=
    framed_contact_generated (W:=W) (g:=f j) e (G j) (cut j) rp room (env j) (y:=0) xD
  have ld : (G 0).flat ∩ (G 1).flat ⊆ Δ := sub.trans sec.le
  have d₀ := framed_vessel_divergence W e (f 0) (f 1) g (G 0) (mid 0) (cut 0) df
  have d₁ := framed_vessel_divergence W e (f 1) (f 0) g (G 1) (mid 1) (cut 1) dg
  rw [← realL]
  exact ⟨zero,affine_disc A hit (frameEntry W e (f 0)) (frameEntry W e (f 1)) v (G 0) (G 1)
    (isOpen_ball.preimage e.continuous) rd pd (geom 0) (geom 1) cl ld ⟨0,zero⟩ d₀ d₁⟩

end AFEquality.Parabolic
