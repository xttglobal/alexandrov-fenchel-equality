/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawWindow
import AFEquality.GapLengthRawStripInterior

/-! Specialize the common-plane and strip-incidence properties to the
common radius of the gap setting. All chord clearance follows from
membership of the two anchors in the fixed window, including crossings
anywhere in the full strip. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module RuledQuadric

def GapRulingWindow.edgeRadius {Ω F a R} {S : GapNullBall Ω F a R} (W : GapRulingWindow S) :=
  (R-W.radius)/4

theorem GapRulingWindow.edgeRadius_pos {Ω F a R} {S : GapNullBall Ω F a R} (W : GapRulingWindow S) :
    0<W.edgeRadius := by dsimp [edgeRadius]; linarith [W.small,S.positive]

theorem GapRulingWindow.gap_segment {Ω F a R} {S : GapNullBall Ω F a R} (W : GapRulingWindow S)
    {j k : Fin 3} (kinds : (j=W.permutation 0 ∧ k=W.permutation 1) ∨ (j=W.permutation 1 ∧ k=W.permutation 0))
    {m d : Space 3} (ne : d ≠ 0) (left : m-d ∈ ball a W.radius) (right : m+d ∈ ball a W.radius)
    (exl : extremeOn Ω F (m-d)) (exr : extremeOn Ω F (m+d))
    (line : d ∈ gapFlatSpace Ω (F j) (m-d))
    (gap : ∀ t ∈ Ioo (-1 : ℝ) 1, ¬extremeOn Ω F (m+t • d)) :
    GapNullBallSegment S j k m d W.edgeRadius := by
  have dif (z) (h : z ∈ ball a W.radius) (e : extremeOn Ω F z) :
      gapFlatSpace Ω (F j) z ≠ gapFlatSpace Ω (F k) z := by
    rcases kinds with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (W.labels z h e).2
    · exact (W.labels z h e).2.symm
  have dis : j ≠ k := fun eq => dif _ left exl (eq ▸ rfl)
  have room (z : Space 3) (hz : z ∈ ball a W.radius) : W.edgeRadius < R-dist z a := by
    have zx : dist z a<W.radius := hz
    dsimp [edgeRadius]
    linarith [W.small,S.positive]
  refine ⟨dis,ne,W.edgeRadius_pos,W.inside left,W.inside right,exl,exr,line,
    dif _ left exl,dif _ right exr,?_,room _ left,room _ right,gap⟩
  intro t ht
  apply W.within_chord left
  have u : 0≤(1-t)/2 := by linarith [ht.2]
  have v : 0≤(1+t)/2 := by linarith [ht.1]
  have hit := (convex_ball a W.radius) left right u v (by ring)
  convert hit using 1
  module

theorem GapRulingWindow.strip_incidences {Ω F a R} {S : GapNullBall Ω F a R} (W : GapRulingWindow S)
    {j k m d} (G : GapNullBallSegment S j k m d W.edgeRadius)
    (left : m-d ∈ ball a W.radius) (right : m+d ∈ ball a W.radius)
    {z : Space 3} (inside : z ∈ intrinsicInterior ℝ (gapEdgeHull Ω (F k) (m-d) (m+d) W.edgeRadius)) :
    ¬extremeOn Ω F z ∧ ∀ x ∈ ball a W.radius, extremeOn Ω F x →
      z ∉ gapRuling Ω (F k) x ∧
      (z ∈ gapRuling Ω (F j) x → gapRuling Ω (F j) x ≤ gapTangentPlane Ω F j k (m-d)) := by
  have cap (p : Space 3) (hp : p ∈ ball a W.radius) :
      gapEdge Ω (F k) p W.edgeRadius ⊆ ball a (W.edgeRadius+W.radius) := by
    rintro w ⟨_,hw⟩
    exact (dist_triangle w p a).trans_lt (add_lt_add_of_le_of_lt (mem_closedBall.mp hw) hp)
  have inc := convexHull_min (union_subset (cap _ left) (cap _ right)) (convex_ball a (W.edgeRadius+W.radius))
  have rz : dist z a < W.edgeRadius+W.radius := inc (intrinsicInterior_subset inside)
  obtain ⟨no,lines⟩ := G.strip_incidences inside
  refine ⟨no,fun x hx ex => lines x (W.inside hx) ex ?_⟩
  have xx : dist x a<W.radius := hx
  dsimp [edgeRadius] at rz
  linarith [dist_triangle z a x,dist_comm a x,W.small,S.positive]

end AFEquality.Parabolic
