/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NoLocalRuledSheets
import AFEquality.RulingGapCompactDistance
import AFEquality.RuledEnvelopeNormalForm

/-! Off-piece extremal exclusion in the normalized envelope.
The signed positive-sheet obstruction is applied to the three given
envelope functions, on their original convexity domain. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric RuledQuadric
open scoped Topology ENNReal

/-- The fixed-width incidence-square input at the indicated point. Both
the local neighborhood and the positive width may depend on that
point. -/
def localIncidenceSquares (r : ℝ) (E : Set (Space 3)) (U F : Space 3 → ℝ) (b : Space 3) : Prop :=
  ∃ δ : ℝ, ∃ N : Set (Space 3), 0<δ ∧ IsOpen N ∧ b∈N ∧ N⊆ball (0 : Space 3) r ∧
    closedBall b δ⊆ball 0 r ∧ ∀ y∈E∩N, height y≠0 → Nonempty (OffPieceIncidenceSquare r δ E U F y)

/-- Off-quadric exclusion for the centered-envelope extreme points.
The only local input is the geometric existence of incidence squares.
Mixed mass, ruling labels, strict sign, and the
contradiction on the extracted sheet are all discharged internally. -/
theorem NormalizedEnvelope.extreme_exclusion {Ω : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ} {R w r : ℝ}
    (envelope : NormalizedEnvelope Ω F R w r) {b : Space 3} (piece : height b=0)
    (source : localIncidenceSquares r {z | extremeOn Ω (fun j => ballEnvelope 0 r (F j)) z}
      (ballEnvelope 0 r (F 0)) (ballEnvelope 0 r (F 1)) b) :
    b ∉ closure ({z | extremeOn Ω (fun j => ballEnvelope 0 r (F j)) z} \ {z | height z=0}) := by
  let G := fun j => ballEnvelope 0 r (F j)
  let E := {z | extremeOn Ω G z}
  have rr : r<R := by linarith [envelope.centered.clearance,envelope.centered.positive]
  have inside : ball (0 : Space 3) r ⊆ Ω := (ball_subset_ball rr.le).trans (ball_subset_closedBall.trans envelope.domain_room)
  have convex (j : Fin 3) : ConvexOn ℝ Ω (G j) := envelope.centered.replacement.convex j
  have incv (j) : ConvexOn ℝ (ball 0 r) (G j) := (convex j).subset inside (convex_ball _ _)
  have original := envelope.centered.replacement.ruled
  have flat (j) (x) (xi : x∈ball (0 : Space 3) r) (level : height x=0) (v : Space 3)
      (hv : v ∈ flatDirectionsOn (ball 0 r) (G j) x) : graphRulingDirection j x v := by
    rw [flatDirectionsOn_restrict envelope.open_domain (convex j) isOpen_ball inside xi] at hv
    exact (original.ruling j x (envelope.centered.adapted _ (ball_subset_closedBall xi) level) v).mp hv
  obtain ⟨δ,N,dp,on,bn,inc,room,available⟩ := source
  intro adherent
  obtain ⟨σ,Y,sign,cy,seq⟩ := one_sided_sequence_of_closure on bn adherent
  have square (n) := available (Y n) (seq n).1 (fun h => by simpa [h] using (seq n).2)
  obtain ⟨p,s,M,η,sp,window,sheets⟩ := sheets_of_incidence_squares dp (incv 0) (incv 1) (flat 0) (flat 1)
    (inc bn) piece room Y cy (fun n => inc (seq n).1.2) (fun n => (seq n).2) (fun n => (square n).some)
  have compact : IsCompact (closure (ball (0 : Space 3) R)) :=
    (isCompact_closedBall (0 : Space 3) R).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have mass := envelope.centered.replacement.null (ball (0 : Space 3) R) Subset.rfl isOpen_ball
  exact no_local_ruled_sheets envelope.open_domain isOpen_ball compact (closure_ball_subset_closedBall.trans envelope.domain_room)
    isOpen_ball (window.trans (ball_subset_ball rr.le)) convex mass original
    (fun x hx => envelope.centered.adapted x (ball_subset_closedBall (window hx)))
    (mem_ball_self sp) sign sheets

/-- The open neighborhood statement at the marked point of the piece. -/
theorem NormalizedEnvelope.neighborhood_of_incidence {Ω : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ} {R w r : ℝ}
    (envelope : NormalizedEnvelope Ω F R w r) {b : Space 3} (piece : height b=0)
    (source : localIncidenceSquares r {z | extremeOn Ω (fun j => ballEnvelope 0 r (F j)) z}
      (ballEnvelope 0 r (F 0)) (ballEnvelope 0 r (F 1)) b) :
    ∃ ρ : ℝ, 0<ρ ∧ ∀ x∈ball b ρ, extremeOn Ω (fun j => ballEnvelope 0 r (F j)) x → height x=0 := by
  have out := envelope.extreme_exclusion piece source
  obtain ⟨ρ,rp,none⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl b out
  exact ⟨ρ,rp,fun x hx ex => by by_contra off; exact none hx (subset_closure ⟨ex,off⟩)⟩

/-- The exact compact exclusion distance for the normalized envelope.
The incidence-square width is local and is not assumed uniform on K. -/
theorem NormalizedEnvelope.compact_extreme_distance {Ω : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ} {R w r : ℝ}
    (envelope : NormalizedEnvelope Ω F R w r) {K : Set (Space 3)} (compact : IsCompact K)
    (piece : ∀ b∈K, height b=0) (source : ∀ b∈K, localIncidenceSquares r
      {z | extremeOn Ω (fun j => ballEnvelope 0 r (F j)) z} (ballEnvelope 0 r (F 0)) (ballEnvelope 0 r (F 1)) b) :
    let E := {z | extremeOn Ω (fun j => ballEnvelope 0 r (F j)) z}
    let Q := {z | height z=0}
    0<offPieceDistance K E Q ∧ ∀ x∈E, infEDist x K<offPieceDistance K E Q → height x=0 :=
  compact_extreme_exclusion_at_distance compact (fun b bk => envelope.extreme_exclusion (piece b bk) (source b bk))

end AFEquality.Parabolic
