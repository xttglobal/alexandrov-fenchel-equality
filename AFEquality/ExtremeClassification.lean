/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MeasureUniqueness
import Mathlib.Tactic.IntervalCases

/-! Substituting the support identities into the equality classification. -/

namespace AFEquality

open Set MeasureTheory

/-- For a fixed tuple, the supported classification gives the extreme-direction version
whenever its mixed area measure has the Schneider support. -/
theorem extreme_equivalence_of_support {d : ℕ} (C : Fin (d+1) → Body (d+3))
    (theoremC : SupportedClassification) (hs : SchneiderFor (Fin.cons (ballBody _) C))
    (K L : Body (d+3)) (hpos : 0 < afVolume K L C) :
    AFEqualityCase K L C ↔ EqualityOn C K L (extremeDirections (Fin.cons (ballBody _) C)) := by
  obtain ⟨μ,hμ,iffμ⟩ := theoremC d C
  obtain ⟨ν,hν,hSupp⟩ := hs
  have eq := iffμ K L hpos
  rwa [hμ.unique hν,hSupp,equalityOn_closure] at eq

/-- The dimension-three support identity, both cases of Theorem 2 and Theorem 1 jointly
imply the extreme-direction classification of the Corollary in all three dimensions. -/
theorem extreme_through_five_of_support_results (theoremC : SupportedClassification)
    (three : ∀ C : Fin 1 → Body 3, SchneiderFor (Fin.cons (ballBody 3) C))
    (four : SchneiderFour) (five : BallSupportFive) : ExtremeClassificationThroughFive := by
  intro d hd C K L hpos
  apply extreme_equivalence_of_support C theoremC _ K L hpos
  interval_cases d
  · exact three C
  · exact four (Fin.cons (ballBody 4) C)
  · exact five C

end AFEquality
