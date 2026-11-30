/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NullBallSupport
import AFEquality.NullExtremeInterior

/-! Mixed area support in dimension four and the geometric
Alexandrov–Fenchel equality criterion through dimension five. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory

/-- Every neighborhood of a function extreme point carries positive
mixed Monge–Ampère mass for a triple of convex functions on ℝ³. -/
theorem local_mass_lower_three : LocalMassLower 3 :=
  Parabolic.local_mass_lower_of_pair_and_empty
    (Parabolic.nullExtremePairAlternative_of_empty_interior (fun S => S.extreme_interior_empty))
    (fun S => S.extreme_interior_empty)

theorem schneider_four : SchneiderFour :=
  fun C => schneider_of_local_mass_lower (m:=2) local_mass_lower_three C

theorem SchneiderFor.support_eq {m : ℕ} {C : Fin m → Body (m+1)} (h : SchneiderFor C) :
    (mixedAreaMeasure C : Measure (Sphere (m+1))).support = closure (extremeDirections C) := by
  obtain ⟨μ,rep,supp⟩ := h
  rwa [(mixedAreaMeasure_represents C).unique rep]

/-- Theorem 2 in dimension four, for the canonical mixed area measure of the given bodies. -/
theorem mixed_area_support_four (C : Fin 3 → Body 4) :
    (mixedAreaMeasure C : Measure (Sphere 4)).support = closure (extremeDirections C) :=
  (schneider_four C).support_eq

theorem ball_support_five : BallSupportFive := ball_support_five_of_four schneider_four

theorem mixed_area_support_five_with_ball (C : Fin 3 → Body 5) :
    (mixedAreaMeasure (Fin.cons (ballBody 5) C) : Measure (Sphere 5)).support =
      closure (extremeDirections (Fin.cons (ballBody 5) C)) :=
  (ball_support_five C).support_eq

theorem geometric_classification_through_five : ExtremeClassificationThroughFive :=
  extreme_classification_through_five_of_four supported_classification schneider_four

end AFEquality
