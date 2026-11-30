/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.EnvelopeWallExclusion
import AFEquality.RulingGapNormalizedExclusion
import AFEquality.RuledEnvelopeQuadric

/-! The local lower support theorem reduces to the quadric incidence
conclusions for the original functions on a null ball. The wall and
sheet exclusions are theorems for the canonical mixed measure. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric RuledQuadric Extrusion

theorem NormalizedEnvelope.no_incidence_at_origin {Ω : Set (Space 3)}
    {F : Fin 3 → Space 3 → ℝ} {R w r : ℝ} (E : NormalizedEnvelope Ω F R w r) :
    ¬ localIncidenceSquares r {z | extremeOn Ω (fun j => ballEnvelope 0 r (F j)) z}
      (ballEnvelope 0 r (F 0)) (ballEnvelope 0 r (F 1)) 0 := by
  intro square
  exact E.extreme_exclusion (b:=0) (by simp [height]) square E.accumulating_extremes

theorem local_mass_lower_of_quadric_incidence (pairs : NullExtremePairAlternative)
    (patch : ∀ (F : Fin 3 → Space 3 → ℝ), (∀ j, ConvexOn ℝ univ (F j)) →
      ∀ a ∈ functionExtremePoints F, ∀ R : ℝ, 0<R → mixedMongeAmpereMass univ (ball a R) F=0 →
      ∃ A O z, ExtremeQuadricPatch univ (ball a R) F A O z)
    (squares : ∀ {Ω : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ} {R w r : ℝ},
      NormalizedEnvelope Ω F R w r →
      localIncidenceSquares r {z | extremeOn Ω (fun j => ballEnvelope 0 r (F j)) z}
        (ballEnvelope 0 r (F 0)) (ballEnvelope 0 r (F 1)) 0) : LocalMassLower 3 := by
  by_contra fail
  obtain ⟨Ω,F,R,w,r,E⟩ := normalized_envelope_of_failure_on_quadric pairs patch fail
  exact E.no_incidence_at_origin (squares E)

end AFEquality.Parabolic
