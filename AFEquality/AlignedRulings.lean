/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.AlignedRulingPlane
import AFEquality.OddRulingAccumulation

/-! A partner whose flats stay in one fixed plane along
the base line forces the remaining ruling to coincide with the base. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module RuledQuadric

theorem GapNullBall.aligned_rulings_force_coincidence {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x ∈ ball a R) (ext : extremeOn Ω F x) (σ : Equiv.Perm (Fin 3)) (H : Submodule ℝ (Space 3))
    (rank : finrank ℝ H=2) (base : gapFlatSpace Ω (F (σ 0)) x ≤ H)
    (diff : gapFlatSpace Ω (F (σ 0)) x ≠ gapFlatSpace Ω (F (σ 1)) x)
    (aligned : ∃ r>0, ∀ y ∈ ball x r, y ∈ gapRuling Ω (F (σ 0)) x → gapFlatSpace Ω (F (σ 1)) y ≤ H) :
    gapFlatSpace Ω (F (σ 0)) x=gapFlatSpace Ω (F (σ 2)) x := by
  obtain ⟨r,rp,on⟩ := aligned
  have partner := on x (mem_ball_self rp) (AffineSubspace.self_mem_mk' ..)
  have fill := two_lines_fill_plane (S.flat_chord hx ext (σ 0)).1 (S.flat_chord hx ext (σ 1)).1 diff rank.le base partner
  have disk := S.tangent_plane_of_aligned hx ext (σ 0) (σ 1) diff H fill.1.symm ⟨r,rp,on⟩
  by_contra different
  exact S.exclude_tangential_plane hx ext σ H rank different disk

end AFEquality.Parabolic
