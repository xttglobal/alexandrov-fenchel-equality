/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NormalizedPhysicalSubstrip
import AFEquality.RawGridQuadricPatch
import AFEquality.ChartLowerSupport
import AFEquality.NormalFormPairAlternative
import AFEquality.Consequences
import AFEquality.EqualityCases

/-! The same empty-interior theorem controls the original null ball and
the perspective envelope in the four-dimensional support proof. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric RuledQuadric

theorem local_mass_lower_of_pair_and_empty (pairs : NullExtremePairAlternative)
    (empty : ∀ {Ω : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ} {R : ℝ}, GapNullBall Ω F 0 R →
      interior ({x | extremeOn Ω F x} ∩ ball (0 : Space 3) R)=∅) : LocalMassLower 3 := by
  by_contra fail
  obtain ⟨Ω,F,R,w,r,E⟩ := normalized_envelope_of_failure_on_quadric pairs
    (raw_quadric_for_normalization pairs (rawCenteredQuadricExistence_of_empty_interior empty)) fail
  exact E.impossible_of_empty (empty E.gap_null_ball)

/-- Empty interior of the extreme set on centered null balls suffices for
the four-dimensional support identity and the five-dimensional equality test. -/
theorem support_and_equality_of_empty_interior
    (empty : ∀ {Ω : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ} {R : ℝ}, GapNullBall Ω F 0 R →
      interior ({x | extremeOn Ω F x} ∩ ball (0 : Space 3) R)=∅) :
    LocalMassLower 3 ∧ SchneiderFour ∧ BallSupportFive ∧ ExtremeClassificationThroughFive := by
  have lower := local_mass_lower_of_pair_and_empty (nullExtremePairAlternative_of_empty_interior empty) empty
  have four : SchneiderFour := fun C => schneider_of_local_mass_lower (m:=2) lower C
  exact ⟨lower,four,ball_support_five_of_four four,
    extreme_classification_through_five_of_four supported_classification four⟩

end AFEquality.Parabolic
