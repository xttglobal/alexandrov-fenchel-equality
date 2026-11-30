/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthAxes

/-! The gap-length input of `line_no_gap_of_two_scales` on the fixed
signed line, with page frames taken at its extreme points. -/

noncomputable section
namespace AFEquality.Parabolic
open Set

/-- At an extreme end, the two oriented line families and the
short-return data needed to apply the gap-length bound. A frame is
needed only at a two-sided gap produced by the short-return property. -/
structure RulingGapEnd (F : Fin 3 → Space 3 → ℝ) (E : Set (Space 3)) (p : Space 3)
    (v : Sphere 3) (ρ' r ℓ : ℝ) where
  partner : Sphere 3
  perfect : p ∈ closure ((E ∩ range (fun t : ℝ => p+t • v.val)) \ {p})
  closed : ∀ d ∈ ({v.val,partner.val,-partner.val} : Set (Space 3)),
    IsClosed (Icc 0 ℓ ∩ rulingExtremeTrace E p d)
  returns : ∀ d ∈ ({v.val,partner.val,-partner.val} : Set (Space 3)),
    (Ioo 0 ℓ ∩ rulingExtremeTrace E p d).Nonempty
  frames : ∀ d a : Space 3,
    ((d=v.val ∧ a=partner.val) ∨ ((d=partner.val ∨ d= -partner.val) ∧ a=v.val)) →
    ∀ y ∈ Ioo 0 ℓ ∩ rulingExtremeTrace E p d, Disjoint (Ioo 0 y) (rulingExtremeTrace E p d) →
      Nonempty (RulingPageCoordinates F E p a (min (ρ'/4) (r/5)))

/-- The `longGap` hypothesis on the original trace, including
translation by t. The same scale h works at every end along the
specified interval. -/
theorem ruling_longGap_callback {F : Fin 3 → Space 3 → ℝ} {E : Set (Space 3)}
    (p : Space 3) (v : Sphere 3) {q ρ' r ℓ : ℝ}
    (rhoPos : 0 < ρ') (radius : 0 < r)
    (ends : ∀ t ∈ Ico 0 q, t ∈ rulingExtremeTrace E p v.val →
      Nonempty (RulingGapEnd F E (p+t • v.val) v ρ' r ℓ)) :
    ∀ t ∈ Ico 0 q, t ∈ rulingExtremeTrace E p v.val →
      (∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo 0 ε, t+s ∉ rulingExtremeTrace E p v.val) →
      ∀ s ∈ Ioo 0 (min (ρ'/4) (r/5)), t+s ∉ rulingExtremeTrace E p v.val := by
  intro t ht mem gap
  let K := (ends t ht mem).some
  have shift (s : ℝ) : p+(t+s) • v.val = (p+t • v.val)+s • v.val := by
    rw [add_smul,add_assoc]
  obtain ⟨ε,pos,empty⟩ := gap
  have start : ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo 0 ε, (p+t • v.val)+s • v.val ∉ E := by
    refine ⟨ε,pos,fun s hs => ?_⟩
    rw [← shift]
    exact empty s hs
  have lower := ruling_gap_length_in_chart v K.partner rhoPos radius K.perfect K.closed K.returns K.frames start
  intro s hs
  change p+(t+s) • v.val ∉ E
  rw [shift]
  exact lower s hs

end AFEquality.Parabolic
