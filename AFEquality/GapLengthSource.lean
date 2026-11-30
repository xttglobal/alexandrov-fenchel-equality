/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRulings
import AFEquality.GapLengthTip
import AFEquality.GapLengthStrip

/-! Construction of a page from the incidence properties of the gap
setting, short returns, and the line germs of the chord dichotomy. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module
open scoped Topology

/-- The planar coordinates of the convex hull of the two
edges. The near edge is the segment of radius r on the s-axis. -/
def gapStripHull (A : Space 3 → Set (Space 3)) (z r : ℝ) (q : Space 3) :=
  convexHull ℝ ((Icc (z-r) (z+r) ×ˢ ({0} : Set ℝ)) ∪
    (fun p : Space 3 => (p 0,p 1)) '' (A q ∩ closedBall q r))

/-- Plane variation on the far edge, stated as nonconstancy on each
neighborhood of its extreme point q, gives a sequence of differing
planes at q. -/
theorem far_edge_variation {E : Set (Space 3)} {A : Space 3 → Set (Space 3)} {q : Space 3}
    {planes : Space 3 → AffineSubspace ℝ (Space 3)}
    (twist : ∀ δ > 0, ∃ p ∈ (E ∩ A q) ∩ ball q δ, ∃ w ∈ (E ∩ A q) ∩ ball q δ,
      planes p ≠ planes w) : q ∈ closure {p | p ∈ E ∩ A q ∧ planes p ≠ planes q} := by
  apply Metric.mem_closure_iff.mpr
  intro δ pos
  obtain ⟨p,hp,w,hw,ne⟩ := twist δ pos
  by_cases e : planes p = planes q
  · exact ⟨w,⟨hw.1,fun eq => ne (e.trans eq.symm)⟩,dist_comm w q ▸ hw.2⟩
  · exact ⟨p,⟨hp.1,e⟩,dist_comm p q ▸ hp.2⟩

/-- The incident lines and planes of one completed gap, in a page
frame: the plane equation for the far end and the planar incidence
with the interior of the edge hull. -/
structure TwoSidedGapIncidence (E N : Set (Space 3)) (B : Space 3 → GapPartnerLine)
    (A : Space 3 → Set (Space 3)) (planes : Space 3 → AffineSubspace ℝ (Space 3))
    (a b : Space 3 → ℝ) (z r : ℝ) (q : Space 3) : Prop where
  partner_line : B q = B (xyz z 0 0)
  common_plane : ∀ p, p ∈ planes q ↔ p 2 = gapTraceSlope B z*p 1
  same_kind : ∀ L ∈ B '' E, ∀ x, (L.axis x,x) ∈ interior (gapStripHull A z r q) →
    L.heightAt x = gapTraceSlope B z*x → L.heightSlope = gapTraceSlope B z
  other_kind : ∀ p ∈ E ∩ N, ∀ s x, (s,x) ∈ interior (gapStripHull A z r q) →
    gapAxialPoint a b p s ≠ xyz s x (gapTraceSlope B z*x)

/-- Build the Cartesian page from the source statements. The extreme
return given by the short-return property may lie beyond the end of the
gap. Taking the first return supplies the far edge. The third coordinate
is unrestricted at every off-axis extreme point. -/
theorem GapLengthLines.page_of_gap_incidence {F E N B a b h}
    (P : GapLengthLines F E N B a b h) {r ℓ : ℝ} (radius : 0 < r) (scale : h ≤ r/5)
    (A : Space 3 → Set (Space 3)) (planes : Space 3 → AffineSubspace ℝ (Space 3))
    (plane_span : ∀ p ∈ E, planes p = affineSpan ℝ (A p ∪ range (B p).point))
    (plane_dim : ∀ p ∈ E, finrank ℝ (planes p).direction = 2)
    (through : ∀ p ∈ E, p ∈ A p)
    (same_line : ∀ q ∈ E, ∀ p ∈ E ∩ A q, A p = A q)
    (twist : ∀ q ∈ E, ∀ δ > 0, ∃ p ∈ (E ∩ A q) ∩ ball q δ, ∃ w ∈ (E ∩ A q) ∩ ball q δ,
      planes p ≠ planes w)
    (directions : ∀ q ∈ E, ContinuousWithinAt (fun p => (B p).axisSlope) E q ∧
      ContinuousWithinAt (fun p => (B p).heightSlope) E q)
    (closed : ∀ z ∈ gapAxisTrace E h, IsClosed (Icc 0 ℓ ∩ (B (xyz z 0 0)).point ⁻¹' E))
    (returns : ∀ z ∈ gapAxisTrace E h, ∃ X ∈ Ioo 0 ℓ, (B (xyz z 0 0)).point X ∈ E ∧
      |X*(B (xyz z 0 0)).axisSlope| ≤ r/8)
    (incidence : ∀ z ∈ gapAxisTrace E h, ∀ y ∈ Ioo 0 ℓ, (B (xyz z 0 0)).point y ∈ E →
      (∀ x ∈ Ioo 0 y, (B (xyz z 0 0)).point x ∉ E) →
      TwoSidedGapIncidence E N B A planes a b z r ((B (xyz z 0 0)).point y)) :
    GapLengthPage F E N B a b h := by
  have complete (z : ℝ) (hz : z ∈ gapAxisTrace E h ∩ gapPageStarts E B) :
      ∃ q ∈ E, 0 < q 1 ∧ |q 0-z| ≤ r/8 ∧ TwoSidedGapIncidence E N B A planes a b z r q := by
    let L := B (xyz z 0 0)
    obtain ⟨X,hX,mem,size⟩ := returns z hz.1
    obtain ⟨y,hy,ext,gap⟩ := gap_partner_far_end hz.2 (closed z hz.1) ⟨X,hX,mem⟩
    have before : y ≤ X := le_of_not_gt (fun late => gap X ⟨hX.1,late⟩ mem)
    have intercept : L.axisIntercept = z := by
      simpa [L,GapPartnerLine.axis] using (P.through_point _ hz.1.2).1
    have bound : |y*L.axisSlope| ≤ r/8 := by
      simp only [abs_mul,abs_of_pos hX.1] at size
      rw [abs_mul,abs_of_pos hy.1]
      exact (mul_le_mul_of_nonneg_right before (abs_nonneg _)).trans size
    refine ⟨L.point y,ext,by simpa [GapPartnerLine.point] using hy.1,?_,
      incidence z hz.1 y hy ext gap⟩
    simpa [GapPartnerLine.point,GapPartnerLine.axis,intercept] using bound
  refine { toGapLengthLines := P, strip := ?_, tip_twist := ?_ }
  · intro z hz
    obtain ⟨q,qe,pos,move,inc⟩ := complete z hz
    have left : (z-r,0) ∈ gapStripHull A z r q :=
      subset_convexHull ℝ _ (Or.inl ⟨⟨le_rfl,by linarith⟩,rfl⟩)
    have right : (z+r,0) ∈ gapStripHull A z r q :=
      subset_convexHull ℝ _ (Or.inl ⟨⟨by linarith,le_rfl⟩,rfl⟩)
    have tip : (q 0,q 1) ∈ gapStripHull A z r q :=
      subset_convexHull ℝ _ (Or.inr ⟨q,⟨through q qe,mem_closedBall_self radius.le⟩,rfl⟩)
    exact gap_page_incidence_of_convex_strip hz.1.1 scale radius pos move
      (convex_convexHull ℝ _) left right tip inc.same_kind inc.other_kind
  · intro z hz
    obtain ⟨q,qe,pos,_,inc⟩ := complete z hz
    refine ⟨q,qe,pos,inc.partner_line,(directions q qe).1,(directions q qe).2,?_⟩
    exact far_edge_twist_of_plane_variation B A planes inc.common_plane plane_span plane_dim
      (fun p e => ⟨through p e,(P.through_point p e).2⟩) qe (same_line q qe)
      (far_edge_variation (twist q qe))

end AFEquality.Parabolic
