/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapIncidenceExclusion

/-! The exact extended distance used in the compact-set form of the
off-quadric exclusion, including the case where no extreme point lies
outside the piece. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric
open scoped ENNReal

def offPieceDistance (K E Q : Set (Space 3)) : ℝ≥0∞ :=
  ⨅ y : ↥(E \ Q), infEDist y.val K

@[simp] theorem offPieceDistance_of_empty {K E Q : Set (Space 3)} (none : E \ Q=∅) :
    offPieceDistance K E Q=⊤ := by simp [offPieceDistance,none]

/-- The extended distance is strictly positive and is itself the
admissible radius. If the set of off-piece extremes is empty, it is
infinite. This includes a possibly empty compact set. -/
theorem compact_extreme_exclusion_at_distance {K E Q : Set (Space 3)} (compact : IsCompact K)
    (excluded : ∀ b ∈ K, b ∉ closure (E \ Q)) :
    0 < offPieceDistance K E Q ∧
      ∀ x ∈ E, infEDist x K < offPieceDistance K E Q → x∈Q := by
  obtain ⟨ρ,positive,avoid⟩ := compact_extreme_exclusion_of_pointwise compact excluded
  constructor
  · apply (ENNReal.ofReal_pos.mpr positive).trans_le
    apply le_iInf
    intro y
    by_contra! small
    exact y.property.2 (avoid ⟨y.property.1,mem_thickening_iff_infEDist_lt.mpr small⟩)
  · intro x xe near
    by_contra outside
    exact near.not_ge (iInf_le (fun y : ↥(E \ Q) => infEDist y.val K) ⟨x,xe,outside⟩)

/-- The exact radius of the compact-set exclusion in the original function
coordinates. The source square and its scale are locally chosen at
each point of the compact set. -/
theorem compact_extreme_exclusion_of_incidence_squares {R : ℝ} {K E : Set (Space 3)} {U F : Space 3 → ℝ}
    (compact : IsCompact K) (cu : ConvexOn ℝ (ball 0 R) U) (cf : ConvexOn ℝ (ball 0 R) F)
    (flatU : ∀ y ∈ ball (0 : Space 3) R, height y=0 → ∀ v ∈ flatDirectionsOn (ball 0 R) U y, graphRulingDirection 0 y v)
    (flatF : ∀ y ∈ ball (0 : Space 3) R, height y=0 → ∀ v ∈ flatDirectionsOn (ball 0 R) F y, graphRulingDirection 1 y v)
    (piece : ∀ x∈K, height x=0)
    (source : ∀ b∈K, ∃ δ : ℝ, ∃ N : Set (Space 3), 0<δ ∧ IsOpen N ∧ b∈N ∧ N⊆ball (0 : Space 3) R ∧
      closedBall b δ⊆ball 0 R ∧ ∀ y∈ E∩N, height y≠0 → Nonempty (OffPieceIncidenceSquare R δ E U F y))
    (positive : ∀ (G : Space 3 → ℝ), (G=F ∨ G=F ∘ sheetReflection) → ∀ p : ℝ×ℝ, ∀ r : ℝ, 0<r →
      ball (gridPoint p.1 p.2) r ⊆ ball (0 : Space 3) R → ∀ η M, ¬LocalRuledSheets (ball (gridPoint p.1 p.2) r) G 1 η M) :
    0 < offPieceDistance K E {y | height y=0} ∧
      ∀ x ∈ E, infEDist x K < offPieceDistance K E {y | height y=0} → height x=0 := by
  apply compact_extreme_exclusion_at_distance compact
  intro b bk
  obtain ⟨δ,N,dp,op,bn,inc,room,square⟩ := source b bk
  exact extreme_exclusion_of_incidence_squares dp cu cf flatU flatF op bn inc (piece b bk) room square positive

end AFEquality.Parabolic
