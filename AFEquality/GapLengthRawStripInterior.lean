/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawStrip

/-! The strip incidence on the relative interior of the entire convex
hull of the two partner edges. The natural chord radii allow
intersections outside the smaller ball of extreme anchors. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module RuledQuadric
open scoped Topology

private theorem edge_directions {Ω : Set (Space 3)} {f : Space 3 → ℝ} {p : Space 3}
    {r : ℝ} (pos : 0<r) {A : AffineSubspace ℝ (Space 3)}
    (edge : gapEdge Ω f p r ⊆ A) : gapFlatSpace Ω f p ≤ A.direction := by
  have base := edge ⟨AffineSubspace.self_mem_mk' p _,mem_closedBall_self pos.le⟩
  intro v hv
  have cont : Continuous (fun t : ℝ => p+t • v) := by fun_prop
  have zero : p+(0 : ℝ) • v ∈ ball p r := by simpa using (mem_ball_self (x := p) pos)
  obtain ⟨s,hs,near⟩ := Metric.mem_nhds_iff.mp ((isOpen_ball.preimage cont).mem_nhds zero)
  let t := s/2
  have ht : 0<t := half_pos hs
  have small : t<s := half_lt_self hs
  have hit := near (show t ∈ ball 0 s by simpa [Real.dist_eq,abs_of_pos ht] using small)
  have tip : p+t • v ∈ A := edge ⟨AffineSubspace.mem_mk'.mpr (by
    simpa using (gapFlatSpace Ω f p).smul_mem t hv),ball_subset_closedBall hit⟩
  apply (A.direction.smul_mem_iff ht.ne').mp
  simpa using AffineSubspace.vsub_mem_direction tip base

theorem GapNullBallSegment.hull_plane {Ω F a R} {S : GapNullBall Ω F a R}
    {j k m d r} (G : GapNullBallSegment S j k m d r) :
    affineSpan ℝ (gapEdgeHull Ω (F k) (m-d) (m+d) r) = gapTangentPlane Ω F j k (m-d) := by
  let H := gapEdgeHull Ω (F k) (m-d) (m+d) r
  let A := affineSpan ℝ H
  let P := gapTangentPlane Ω F j k (m-d)
  have eq := G.common_plane_contact.1
  have first : gapEdge Ω (F k) (m-d) r ⊆ H := fun _ h => subset_convexHull ℝ _ (Or.inl h)
  have second : gapEdge Ω (F k) (m+d) r ⊆ H := fun _ h => subset_convexHull ℝ _ (Or.inr h)
  have ap : m-d ∈ A := subset_affineSpan ℝ H (first ⟨AffineSubspace.self_mem_mk' _ _,mem_closedBall_self G.positive.le⟩)
  have aq : m+d ∈ A := subset_affineSpan ℝ H (second ⟨AffineSubspace.self_mem_mk' _ _,mem_closedBall_self G.positive.le⟩)
  have l (z : Space 3) : gapRuling Ω (F k) z ≤ gapTangentPlane Ω F j k z :=
    (AffineSubspace.mk'_le_mk'_iff z).mpr le_sup_right
  have inc : H ⊆ P := by
    apply convexHull_min _ P.convex
    rintro z (⟨hz,_⟩|⟨hz,_⟩)
    · exact l _ hz
    · change z ∈ gapTangentPlane Ω F j k (m-d)
      rw [eq]; exact l _ hz
  have upper : A≤P := affineSpan_le.mpr inc
  have dn : d ∈ A.direction := by
    apply (A.direction.smul_mem_iff (by norm_num : (2 : ℝ)≠0)).mp
    have d2 : (m+d)-(m-d) ∈ A.direction := AffineSubspace.vsub_mem_direction aq ap
    rwa [show (m+d)-(m-d)=(2 : ℝ) • d by module] at d2
  have rank := (S.flat_chord G.left_ball G.left_extreme j).1
  have span : ℝ ∙ d=gapFlatSpace Ω (F j) (m-d) := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr G.axis) (by rw [rank,finrank_span_singleton G.distinct])
  have lower : P.direction ≤ A.direction := by
    dsimp only [P,gapTangentPlane]
    rw [AffineSubspace.direction_mk']
    exact sup_le (span ▸ (Submodule.span_singleton_le_iff_mem ..).mpr dn)
      (edge_directions G.positive (first.trans (subset_affineSpan ℝ H)))
  exact (AffineSubspace.eq_iff_direction_eq_of_mem ap (upper ap)).mpr
    ((AffineSubspace.direction_le upper).antisymm lower)

theorem GapNullBallSegment.strip_incidences {Ω F a R} {S : GapNullBall Ω F a R}
    {j k m d r} (G : GapNullBallSegment S j k m d r)
    {z : Space 3} (inside : z ∈ intrinsicInterior ℝ (gapEdgeHull Ω (F k) (m-d) (m+d) r)) :
    ¬extremeOn Ω F z ∧ ∀ x ∈ ball a R, extremeOn Ω F x → dist z x < R-dist x a →
      z ∉ gapRuling Ω (F k) x ∧
      (z ∈ gapRuling Ω (F j) x → gapRuling Ω (F j) x ≤ gapTangentPlane Ω F j k (m-d)) := by
  let H := gapEdgeHull Ω (F k) (m-d) (m+d) r
  let P := gapTangentPlane Ω F j k (m-d)
  have plane : affineSpan ℝ H = P := G.hull_plane
  obtain ⟨_,dim,p,contact⟩ := G.common_plane_contact
  have zh : z ∈ H := intrinsicInterior_subset inside
  have zp : z ∈ P := plane ▸ subset_affineSpan ℝ H zh
  have zc := contact zh
  have faces := simplex_subset_flatFace (S.convex k) inside contact
  have dirs : P.direction ≤ gapFlatSpace Ω (F k) z := by
    rw [← plane,direction_affineSpan,vectorSpan_eq_span_vsub_set_right ℝ zh,Submodule.span_le]
    rintro v ⟨y,hy,rfl⟩
    apply Submodule.subset_span
    rw [flatDirectionsOn_eq_lineGerms (S.convex k) zc.1 zc.2]
    exact (faces hy).2
  have rank := Submodule.finrank_mono dirs
  change finrank ℝ P.direction=2 at dim
  have hullIn : H ⊆ ball a R := by
    apply convexHull_min _ (convex_ball a R)
    rintro y (⟨_,hy⟩|⟨_,hy⟩)
    · exact (dist_triangle y (m-d) a).trans_lt (by linarith [mem_closedBall.mp hy,G.left_radius])
    · exact (dist_triangle y (m+d) a).trans_lt (by linarith [mem_closedBall.mp hy,G.right_radius])
  have ne : ¬extremeOn Ω F z := by
    intro ez
    have one := (S.flat_chord (hullIn zh) ez k).1
    omega
  refine ⟨ne,?_⟩
  intro x hx ex near
  constructor
  · intro onLine
    obtain ⟨one,_,along⟩ := S.flat_chord hx ex k
    rw [(along z onLine near).1,one,dim] at rank
    omega
  · intro onLine
    obtain ⟨_,_,along⟩ := S.flat_chord hx ex j
    have cap := (along z onLine near).2.2 k G.entries.symm
    have same : P.direction = gapFlatSpace Ω (F k) z :=
      Submodule.eq_of_le_of_finrank_le dirs (dim.symm ▸ cap)
    have sub := S.nonextreme_on_chord hx ex j onLine near ne k
    rw [← same] at sub
    have atZ := S.ruling_at hx ex j onLine near
    rw [← atZ]
    change AffineSubspace.mk' z _ ≤ P
    rw [← AffineSubspace.mk'_eq (s := P) zp]
    exact (AffineSubspace.mk'_le_mk'_iff z).mpr ((along z onLine near).1 ▸ sub)

end AFEquality.Parabolic
