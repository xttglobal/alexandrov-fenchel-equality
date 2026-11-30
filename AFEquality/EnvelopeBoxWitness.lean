/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledEnvelopeNormalForm
import AFEquality.RuledWallGeometry
import AFEquality.WallWitnessExclusion

/-! A normalized envelope forces an off-quadric extreme or wall on every
sufficiently small box. The separator maps, ruling windows and all facet
exclusions are derived from the original definition of that envelope. -/

noncomputable section
namespace AFEquality.Parabolic

open Set Metric

private theorem noFacet_of_crossings {Ω : Set (Space 3)} {G : Fin 3 → Space 3 → ℝ}
    {r : ℝ} (cross : noRuledBoxCrossing Ω G r) :
    NoFacetCrossing Ω (G 0) r 0 r ∧ NoFacetCrossing Ω (G 1) r 1 r ∧
      NoFacetCrossing Ω (G 2) r 2 (2*r^2) := by
  refine ⟨?_,?_,?_⟩ <;> intro p a ba lo b bb hi ca cb
  · exact (cross 0 p a ba b bb ca cb).1 lo hi
  · exact (cross 1 p a ba b bb ca cb).1 lo hi
  · exact (cross 2 p a ba b bb ca cb).2 lo hi

theorem NormalizedEnvelope.off_quadric_boxes {Ω : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ}
    {R w n : ℝ} (E : NormalizedEnvelope Ω F R w n) :
    let G := fun i => ballEnvelope 0 n (F i)
    ∃ δ : ℝ, 0 < δ ∧ ∀ r, 0 < r → r ≤ δ → ∃ x ∈ parabolicBox r,
      height x ≠ 0 ∧ (RuledQuadric.extremeOn Ω G x ∨ BoxWallAt Ω G x) := by
  intro G
  let N := ball (0 : Space 3) n
  have inc : N ⊆ Ω := (ball_subset_closedBall.trans (closedBall_subset_closedBall
    (by linarith [E.centered.positive,E.centered.clearance] : n ≤ R))).trans E.domain_room
  obtain ⟨L,lp,grid⟩ := E.centered.windows
  obtain ⟨δ,dp,cross⟩ := E.centered.crossing
  refine ⟨min δ (L/8),lt_min dp (by positivity),?_⟩
  intro r rp rs
  have small : 7*r<L := by linarith [rs.trans (min_le_right ..)]
  obtain ⟨box,hCross⟩ := cross r rp (rs.trans (min_le_left ..))
  obtain ⟨n0,n1,n2⟩ := noFacet_of_crossings hCross
  let J := Icc (-L) L
  have window {s : ℝ} (sl : s ≤ L) : Icc (-s) s ⊆ J :=
    Icc_subset_Icc (neg_le_neg sl) sl
  have adapt (x) (hx : x ∈ N) := E.centered.adapted x (ball_subset_closedBall hx)
  have cv (i) : ConvexOn ℝ Ω (G i) := E.centered.replacement.convex i
  have data (j : Fin 3) (odd : j ≠ 0) :=
    E.centered.replacement.ruled.double_affinity E.open_domain (convex_ball _ _) inc adapt odd (cv j)
  have edge {s t : ℝ} (hs : |s| ≤ L) (ht : t ∈ J) : gridPoint s t ∈ N :=
    (grid s t (by linarith) (by linarith [(abs_le.mpr ht : |t|≤L)])).1
  have ruled (j : Fin 3) (odd : j≠0) : AffineRuledWindow Ω N (G j) J L := by
    have left (t) (ht : t ∈ J) := edge (s := -L) (by simp [abs_of_pos lp]) ht
    have right (t) (ht : t ∈ J) := edge (s := L) (by simp [abs_of_pos lp]) ht
    refine ⟨left,right,?_⟩
    intro t ht
    have affine : affineOnDoubleRulings N (G j) := (data j odd).1
    obtain ⟨a,b,row⟩ := affine t
    rw [row _ (left _ ht),row _ (right _ ht),row _ (edge (s:=0) (by simpa using lp.le) ht)]
    ring
  have f := ruled 1 (by decide)
  have g := ruled 2 (by decide)
  have pair := exists_ruled_separator_pair f g E.open_domain (cv 1) (cv 2) (convex_ball _ _) inc
    (data 1 (by decide)).2 isCompact_Icc (window (by linarith)) box rp small n1 n2
  let sep := fixedRuledSeparators pair E.open_domain (cv 0) (box.trans inc) rp n0
  have x := sep.2.off_quadric_witness sep.1 E.open_domain (convex_ball _ _) inc isCompact_Icc rp
    (by linarith) box (window (by linarith)) (cv 0) (cv 1) (cv 2) f g
  have vec : ![G 0,G 1,G 2] = G := by funext i; fin_cases i <;> rfl
  rwa [vec] at x

end AFEquality.Parabolic
