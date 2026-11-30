/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallBoundaryChain
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Normed.Module.Connected

/-! Intrinsic topology of a compact planar wall. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter Module
open scoped Topology

theorem planar_boundary_preconnected {C : Set (Space 3)} (cv : Convex ℝ C) (comp : IsCompact C)
    (nonempty : C.Nonempty) (dim : finrank ℝ (affineSpan ℝ C).direction=2) :
    IsPreconnected (intrinsicFrontier ℝ C) := by
  obtain ⟨p,hp⟩ := nonempty
  let V := affineSpan ℝ C
  let a : V := ⟨p,subset_affineSpan ℝ C hp⟩
  letI : Nonempty V := ⟨a⟩
  let e := AffineIsometryEquiv.vaddConst ℝ a
  let D : Set V := Subtype.val ⁻¹' C
  let S : Set V.direction := e ⁻¹' D
  have cvS : Convex ℝ S := cv.affine_preimage (V.subtype.comp e.toAffineEquiv.toAffineMap)
  have cD : IsCompact D := V.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage comp
  have cS : IsCompact S := e.toHomeomorph.isCompact_preimage.mpr cD
  have di : (interior D).Nonempty := image_nonempty.mp
    (Set.Nonempty.intrinsicInterior cv ⟨p,hp⟩)
  have si : (interior S).Nonempty := by
    change (interior (e.toHomeomorph ⁻¹' D)).Nonempty
    rw [← e.toHomeomorph.preimage_interior]
    exact e.surjective.nonempty_preimage.mpr di
  obtain ⟨f,_,_,ballEq⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall cvS si cS.isBounded
  have rk : 1 < Module.rank ℝ V.direction := by rw [← finrank_eq_rank,dim]; norm_num
  have connected : IsPreconnected (frontier S) := by
    apply f.isInducing.isPreconnected_image.mp
    rw [ballEq]
    exact isPreconnected_sphere rk _ _
  have transferred := connected.image e.toHomeomorph e.continuous.continuousOn
  change IsPreconnected (e.toHomeomorph '' frontier (e.toHomeomorph ⁻¹' D)) at transferred
  rw [e.toHomeomorph.image_frontier,e.toHomeomorph.surjective.image_preimage] at transferred
  exact transferred.image Subtype.val continuous_subtype_val.continuousOn

/-- A compact set in an affine space stays in any ball centered at one of
its points that contains its intrinsic frontier. A point maximizing distance
can be pushed radially outward whenever it belongs to the intrinsic interior. -/
theorem subset_ball_of_intrinsic_frontier {C : Set (Space 3)} (comp : IsCompact C)
    {p : Space 3} (hp : p ∈ C) {r : ℝ} (hr : 0 ≤ r)
    (bd : intrinsicFrontier ℝ C ⊆ closedBall p r) : C ⊆ closedBall p r := by
  obtain ⟨x,hx,maximum⟩ := comp.exists_isMaxOn ⟨p,hp⟩ (continuous_id.dist (continuous_const (y:=p))).continuousOn
  suffices inside : dist x p ≤ r from fun y hy => (maximum hy).trans inside
  by_contra! far
  have positive := hr.trans_lt far
  have vpos : 0 < ‖x-p‖ := by rwa [← dist_eq_norm]
  let V := affineSpan ℝ C
  have dir : x-p ∈ V.direction := V.vsub_mem_direction (subset_affineSpan ℝ C hx) (subset_affineSpan ℝ C hp)
  let l (t : ℝ) : V := ⟨x+t • (x-p),by
    simpa only [vadd_eq_add,add_comm] using AffineSubspace.vadd_mem_of_mem_direction
      (V.direction.smul_mem t dir) (subset_affineSpan ℝ C hx)⟩
  have zero : (l 0 : Space 3)=x := by simp [l]
  have internal : l 0 ∈ interior (Subtype.val ⁻¹' C : Set V) := by
    by_contra outside
    exact far.not_ge (bd (mem_intrinsicFrontier.mpr ⟨l 0,⟨subset_closure (by change (l 0 : Space 3) ∈ C; rwa [zero]),outside⟩,zero⟩))
  have continuous : Continuous l := (show Continuous (fun t : ℝ => x+t • (x-p)) by fun_prop).subtype_mk _
  have near : ∀ᶠ t : ℝ in 𝓝 0, l t ∈ interior (Subtype.val ⁻¹' C : Set V) :=
    (continuous.tendsto 0) (isOpen_interior.mem_nhds internal)
  obtain ⟨t,gt,hi⟩ := (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)
    (near.filter_mono nhdsWithin_le_nhds)).exists
  have hi' : l t ∈ (Subtype.val ⁻¹' C : Set V) := interior_subset hi
  have m : dist (x+t • (x-p)) p ≤ dist x p := maximum hi'
  have eq : x+t • (x-p)-p=(1+t) • (x-p) := by rw [add_smul,one_smul]; abel
  rw [dist_eq_norm,eq,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ 1+t),dist_eq_norm] at m
  nlinarith only [m,mul_pos gt vpos]

end AFEquality.Parabolic
