/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NormalFormDistinctGrid
import AFEquality.DistinctRulingsNoGaps
import AFEquality.DistinctPairTransport

/-! The pair alternative: at each extreme point in the inner half of a
null ball, two of the three flat lines coincide. The only analytic input
in this formulation is the empty interior of the extreme set on centered
null balls. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter Module RuledQuadric
open scoped Topology

/-- Exclusion of three distinct rulings on the original centered null
ball. A no-gap neighborhood and empty interior already exclude three
distinct lines at its center. -/
theorem GapNullBall.not_injective_of_no_gaps {Ω F R} (S : GapNullBall Ω F 0 R)
    (ext : extremeOn Ω F 0) (empty : interior ({z | extremeOn Ω F z}∩ball (0 : Space 3) R)=∅)
    {c : ℝ} (cp : 0<c) (room : c≤R/4)
    (noGap : ∀ x∈ball (0 : Space 3) c, extremeOn Ω F x → ∀ j z, z∈ball (0 : Space 3) c →
      z∈gapRuling Ω (F j) x → extremeOn Ω F z) :
    ¬Function.Injective (fun j => gapFlatSpace Ω (F j) 0) := by
  intro inj
  have at0 := mem_ball_self (x:=(0 : Space 3)) S.positive
  obtain ⟨b,bp,stable⟩ := Metric.mem_nhds_iff.mp (S.injective_flats_near at0 ext inj)
  let r := min c b
  have rp : 0<r := lt_min cp bp
  have rc : r≤c := min_le_left ..
  have rb : r≤b := min_le_right ..
  have small : 3*r≤R := by linarith
  have distinct (z) (hz : z∈ball (0 : Space 3) r) := stable ((ball_subset_ball rb) hz)
  have lines (z) (hz : z∈ball (0 : Space 3) r) (ex : extremeOn Ω F z) (j : Fin 3) (v)
      (hi : v∈ball (0 : Space 3) r) := noGap z ((ball_subset_ball rc) hz) ex j v ((ball_subset_ball rc) hi)
  obtain ⟨δ,dp,_,⟨P⟩⟩ := S.raw_center_grid ext rp small (fun z hz ex => (distinct z hz ex).ne (by decide)) lines
  exact P.not_all_distinct S small dp (subset_empty_iff.mp ((interior_mono (inter_subset_inter_right _
    (ball_subset_ball (show r≤R by linarith)))).trans_eq empty)) lines distinct

theorem GapNullBall.not_injective_at_center {Ω F R} (S : GapNullBall Ω F 0 R)
    (ext : extremeOn Ω F 0) (empty : interior ({z | extremeOn Ω F z}∩ball (0 : Space 3) R)=∅) :
    ¬Function.Injective (fun j => gapFlatSpace Ω (F j) 0) := by
  intro inj
  obtain ⟨c,cp,room,noGap⟩ := S.distinct_rulings_no_gaps (mem_ball_self S.positive) ext inj
  exact S.not_injective_of_no_gaps ext empty cp (by simpa using room) noGap inj

/-- The normalization step. A translation to a null subball
centered at each extreme point reduces the whole half-ball to the centered
exclusion. -/
theorem nullExtremePairAlternative_of_empty_interior
    (empty : ∀ {Ω : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ} {R : ℝ}, GapNullBall Ω F 0 R →
      interior ({z | extremeOn Ω F z}∩ball (0 : Space 3) R)=∅) : NullExtremePairAlternative := by
  exact nullExtremePairAlternative_of_centered (fun S ex => S.not_injective_at_center ex (empty S))

/-- The pair alternative in the original tuple and coordinates. One permutation
selects the coincident pair throughout a neighborhood of the given extreme. -/
theorem GapNullBall.fixed_pair_of_empty_interior {Ω F a R} (S : GapNullBall Ω F a R)
    (ex : extremeOn Ω F a)
    (empty : ∀ {U : Set (Space 3)} {G : Fin 3 → Space 3 → ℝ} {r : ℝ}, GapNullBall U G 0 r →
      interior ({z | extremeOn U G z}∩ball (0 : Space 3) r)=∅) :
    ∃ (σ : Equiv.Perm (Fin 3)) (ε : ℝ), 0<ε ∧ ε≤R/4 ∧ ∀ x∈ball a ε, extremeOn Ω F x →
      gapFlatSpace Ω (F (σ 1)) x=gapFlatSpace Ω (F (σ 2)) x ∧
      gapFlatSpace Ω (F (σ 0)) x≠gapFlatSpace Ω (F (σ 1)) x := by
  apply fixed_pair_of_exclusion S.open_domain a S.positive S.contains F S.convex S.nullity ex
  intro x hx ext
  rcases nullExtremePairAlternative_of_empty_interior empty Ω S.open_domain F S.convex
    a R S.positive S.contains S.nullity x hx ext with eq|eq|eq
  · exact ⟨0,1,by decide,eq⟩
  · exact ⟨0,2,by decide,eq⟩
  · exact ⟨1,2,by decide,eq⟩

end AFEquality.Parabolic
