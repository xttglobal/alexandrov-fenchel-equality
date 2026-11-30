/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawGerms

/-! The common gap plane, affine partner edges, and the whole strip in
the original null ball. The axis may be either kind of ruling. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module RuledQuadric
open scoped Topology

def gapTangentPlane (Ω : Set (Space 3)) (F : Fin 3 → Space 3 → ℝ) (j k : Fin 3) (x : Space 3) :=
  AffineSubspace.mk' x (gapFlatSpace Ω (F j) x ⊔ gapFlatSpace Ω (F k) x)

def gapEdge (Ω : Set (Space 3)) (f : Space 3 → ℝ) (x : Space 3) (r : ℝ) :=
  (gapRuling Ω f x : Set (Space 3)) ∩ closedBall x r

def gapEdgeHull (Ω : Set (Space 3)) (f : Space 3 → ℝ) (p q : Space 3) (r : ℝ) :=
  convexHull ℝ (gapEdge Ω f p r ∪ gapEdge Ω f q r)

/-- A two-sided gap on the entry ruling. The clearance conditions
are precisely those needed for the natural chords about its endpoints. -/
structure GapNullBallSegment {Ω F a R} (S : GapNullBall Ω F a R)
    (j k : Fin 3) (m d : Space 3) (r : ℝ) : Prop where
  entries : j ≠ k
  distinct : d ≠ 0
  positive : 0<r
  left_ball : m-d ∈ ball a R
  right_ball : m+d ∈ ball a R
  left_extreme : extremeOn Ω F (m-d)
  right_extreme : extremeOn Ω F (m+d)
  axis : d ∈ gapFlatSpace Ω (F j) (m-d)
  left_different : gapFlatSpace Ω (F j) (m-d) ≠ gapFlatSpace Ω (F k) (m-d)
  right_different : gapFlatSpace Ω (F j) (m+d) ≠ gapFlatSpace Ω (F k) (m+d)
  clearance : ∀ t ∈ Icc (-1 : ℝ) 1, dist (m+t • d) (m-d) < R-dist (m-d) a
  left_radius : r < R-dist (m-d) a
  right_radius : r < R-dist (m+d) a
  gap : ∀ t ∈ Ioo (-1 : ℝ) 1, ¬extremeOn Ω F (m+t • d)

theorem two_lines_fill_plane {A B V : Submodule ℝ (Space 3)}
    (a : finrank ℝ A=1) (b : finrank ℝ B=1) (diff : A≠B) (cap : finrank ℝ V≤2)
    (av : A≤V) (bv : B≤V) : A ⊔ B=V ∧ finrank ℝ V=2 := by
  have strict : A < A ⊔ B := lt_of_le_of_ne le_sup_left (fun eq =>
    diff ((Submodule.eq_of_le_of_finrank_le (show B ≤ A from eq.symm ▸ le_sup_right)
      (a.trans b.symm).le).symm))
  have more := Submodule.finrank_lt_finrank_of_lt strict
  have le := sup_le av bv
  have rk := Submodule.finrank_mono le
  exact ⟨Submodule.eq_of_le_of_finrank_le le (by omega),by omega⟩

/-- The common plane at the gap ends, together with an original
supporting covector whose contact set contains the convex hull of the
full closed partner edges. -/
theorem GapNullBallSegment.common_plane_contact {Ω F a R} {S : GapNullBall Ω F a R}
    {j k m d r} (G : GapNullBallSegment S j k m d r) :
    gapTangentPlane Ω F j k (m-d) = gapTangentPlane Ω F j k (m+d) ∧
    finrank ℝ (gapTangentPlane Ω F j k (m-d)).direction = 2 ∧
    ∃ p : Space 3 →L[ℝ] ℝ, gapEdgeHull Ω (F k) (m-d) (m+d) r ⊆ contactSet Ω (F k) p := by
  let T := gapFlatSpace Ω (F j) (m-d)
  let V := gapFlatSpace Ω (F k) m
  have Tline : ∀ t : ℝ, m+t • d ∈ gapRuling Ω (F j) (m-d) := by
    intro t
    apply AffineSubspace.mem_mk'.mpr
    change (m+t • d)-(m-d) ∈ T
    rw [show (m+t • d)-(m-d)=(t+1) • d by module]
    exact T.smul_mem _ G.axis
  have inDomain (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : m+t • d ∈ Ω :=
    S.contains (ball_subset_closedBall (show m+t • d ∈ ball a R from
      (dist_triangle _ (m-d) a).trans_lt (by linarith [G.clearance t ht])))
  have axial (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : d ∈ gapFlatSpace Ω (F k) (m+t • d) :=
    S.nonextreme_on_chord G.left_ball G.left_extreme j (Tline t) (G.clearance t ⟨ht.1.le,ht.2.le⟩)
      (G.gap t ht) k G.axis
  obtain ⟨p,pl,pr,dm,left,right⟩ := gap_contact_across S.open_domain (S.convex k) m d inDomain axial
  obtain ⟨baseRank,_,chord⟩ := S.flat_chord G.left_ball G.left_extreme j
  have midLine : m ∈ gapRuling Ω (F j) (m-d) := by simpa using Tline 0
  have midRoom : dist m (m-d)<R-dist (m-d) a := by simpa using G.clearance 0 (by constructor <;> norm_num)
  have cap : finrank ℝ V ≤ 2 := (chord _ midLine midRoom).2.2 k G.entries.symm
  have rightLine : m+d ∈ gapRuling Ω (F j) (m-d) := by simpa using Tline 1
  have rightRoom : dist (m+d) (m-d)<R-dist (m-d) a := by simpa using G.clearance 1 (by constructor <;> norm_num)
  have same := (chord _ rightLine rightRoom).1
  have span : ℝ ∙ d=T := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr G.axis)
    (by rw [show finrank ℝ T=1 from baseRank,finrank_span_singleton G.distinct])
  have tv : T≤V := span ▸ (Submodule.span_singleton_le_iff_mem ..).mpr dm
  have l := two_lines_fill_plane baseRank (S.flat_chord G.left_ball G.left_extreme k).1 G.left_different cap tv left
  have q := two_lines_fill_plane (same ▸ baseRank) (S.flat_chord G.right_ball G.right_extreme k).1
    G.right_different cap (same ▸ tv) right
  have ml : m ∈ gapTangentPlane Ω F j k (m-d) := by
    apply AffineSubspace.mem_mk'.mpr
    change m-(m-d) ∈ _
    rw [sub_sub_cancel,l.1]; exact dm
  have mr : m ∈ gapTangentPlane Ω F j k (m+d) := by
    apply AffineSubspace.mem_mk'.mpr
    change m-(m+d) ∈ _
    rw [show m-(m+d) = -d by abel,q.1]; exact V.neg_mem dm
  refine ⟨(AffineSubspace.eq_iff_direction_eq_of_mem ml mr).mpr ?_,?_,p,?_⟩
  · simpa only [gapTangentPlane,AffineSubspace.direction_mk'] using l.1.trans q.1.symm
  · rw [gapTangentPlane,AffineSubspace.direction_mk',l.1]; exact l.2
  · apply convexHull_min _ (convex_contactSet (S.convex k) p)
    rintro y (⟨hy,hb⟩|⟨hy,hb⟩)
    · exact S.ruling_contact G.left_ball G.left_extreme k pl hy ((mem_closedBall.mp hb).trans_lt G.left_radius)
    · exact S.ruling_contact G.right_ball G.right_extreme k pr hy ((mem_closedBall.mp hb).trans_lt G.right_radius)

end AFEquality.Parabolic
