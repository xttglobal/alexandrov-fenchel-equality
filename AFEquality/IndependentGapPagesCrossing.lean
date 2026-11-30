/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NullChordDichotomy

/-! A natural ruling chord through an extreme cannot cross a planar
flat transversely. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module RuledQuadric

theorem GapNullBall.ruling_in_partner_plane {Ω F a R} (S : GapNullBall Ω F a R)
    {x z : Space 3} (hx : x∈ball a R) (ex : extremeOn Ω F x) {j k : Fin 3}
    (line : z∈gapRuling Ω (F j) x) (near : dist z x<R-dist x a)
    (rank : finrank ℝ (gapFlatSpace Ω (F k) z)=2) :
    j≠k ∧ ¬extremeOn Ω F z ∧ gapRuling Ω (F j) x ≤ gapRuling Ω (F k) z := by
  have rz : finrank ℝ (gapFlatSpace Ω (F j) z)=1 := by
    obtain ⟨one,_,prop⟩ := S.flat_chord hx ex j
    rwa [(prop z line near).1]
  have ne : j≠k := by rintro rfl; omega
  have zb : z∈ball a R := (dist_triangle z x a).trans_lt (by linarith)
  refine ⟨ne,fun ez => absurd (S.flat_chord zb ez k).1 (by omega),?_⟩
  have same := S.ruling_at hx ex j line near
  have dir := S.partner_plane_contains hx ex j k ne line near rank
  rw [← same]
  apply (AffineSubspace.mk'_le_mk'_iff z).mpr
  rw [((S.flat_chord hx ex j).2.choose_spec z line near).1]
  exact dir

end AFEquality.Parabolic

