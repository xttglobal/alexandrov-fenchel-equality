/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SupportedSufficiency
import AFEquality.UpperSupportBodies
import AFEquality.DirectionDescent

/-! Consequences using the mixed area measures of the given bodies. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory

/-- Theorem 2 in dimension five follows from Theorem 2 in dimension four via the upper
support inclusion and projection to a hyperplane that preserves the rank of every
relevant subcollection. -/
theorem ball_support_five_of_four (four : SchneiderFour) : BallSupportFive := by
  intro C
  let μ (P : Body 5) : Measure (Sphere 5) := mixedAreaMeasure (Fin.cons P C)
  have repr (P : Body 5) : IsMixedAreaMeasure (Fin.cons P C) (μ P) := mixedAreaMeasure_represents _
  have upper := upper_support_bodies (Fin.cons (ballBody 5) C)
  exact ⟨μ (ballBody 5),repr _,(upper.1.trans upper.2).antisymm
    (lower_ball_five_of_schneider_four four C μ repr)⟩

/-- The support classification in all dimensions and the four-dimensional support
identity together imply the extreme-direction equivalence through dimension five. -/
theorem extreme_classification_through_five_of_four (theoremC : SupportedClassification)
    (four : SchneiderFour) : ExtremeClassificationThroughFive :=
  Extrusion.extreme_through_five_of_headlines theoremC four (ball_support_five_of_four four)

end AFEquality
