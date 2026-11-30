/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FixedBoxWitness
import AFEquality.RuledPieceNull

/-! The point forced by the three chosen separators lies off the
quadric. The two remaining alternatives are stated in the original coordinates. -/

noncomputable section
namespace AFEquality.Parabolic

open Set MeasureTheory

theorem RuledSeparatorPair.off_quadric_witness
    {Ω N : Set (Space 3)} {J : Set ℝ} {W r : ℝ} {u f g : Space 3 → ℝ}
    (P : RuledSeparatorPair Ω f g J r) (odd : AssignedSeparator Ω u r 0 r)
    (ho : IsOpen Ω) (cv : Convex ℝ N) (inc : N ⊆ Ω) (compact : IsCompact J)
    (hr : 0 < r) (small : r < W) (box : parabolicBox r ⊆ N) (window : Icc (-r) r ⊆ J)
    (hu : ConvexOn ℝ Ω u) (hf : ConvexOn ℝ Ω f) (hg : ConvexOn ℝ Ω g)
    (hwf : AffineRuledWindow Ω N f J W) (hwg : AffineRuledWindow Ω N g J W) :
    ∃ x ∈ parabolicBox r, height x ≠ 0 ∧
      (BoxExtremeAt Ω ![u,f,g] x ∨ BoxWallAt Ω ![u,f,g] x) := by
  let F : Fin 3 → Space 3 → ℝ := ![u,f,g]
  let ξ : ∀ j, AssignedSeparator Ω (F j) r j (boxWidth r j) :=
    Fin.cases odd (Fin.cases P.first (Fin.cases P.second (fun i => i.elim0)))
  have convex (j) : ConvexOn ℝ Ω (F j) := by fin_cases j; exact hu; exact hf; exact hg
  have null := P.null_quadric_values (u:=u) odd.toFun ho cv inc compact (hr.trans small)
    small window hf hg hwf hwg
  obtain ⟨c,avoid,_,x,hx,levels,cases⟩ :=
    selected_box_witness hr ho (box.trans inc) F convex ξ null
  refine ⟨x,hx,fun onQ => avoid ?_,cases⟩
  exact ⟨x,hx,onQ,levels 0,levels 1,levels 2⟩

end AFEquality.Parabolic
