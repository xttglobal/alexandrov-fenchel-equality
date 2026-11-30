/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawNormalized
import AFEquality.GapLengthRawPerfect

/-! Plane variation on odd and double rulings closes the
uniform gap bound and its application at each marked piece point. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric RuledQuadric

/-- Plane variation in the intrinsic coordinates used to construct each page. -/
theorem gap_ruling_plane_variation : GapRulingPlaneVariation :=
  fun {_ _ _ _} S {_} hx ex => S.ruling_varying_plane hx ex

/-- The local gap-length lower bound for the envelope. -/
theorem NormalizedEnvelope.local_gap_bound {Ω F R w r} (env : NormalizedEnvelope Ω F R w r)
    {b : Space 3} (bi : b ∈ ball (0 : Space 3) r) (level : height b=0) :
    localRulingGapBound Ω (fun j => ballEnvelope 0 r (F j)) b :=
  env.local_gap_bound_of_variation bi level gap_ruling_plane_variation

/-- In the neighborhood of a marked point every entry ruling of an extreme
point consists of extreme points as long as it stays in the neighborhood. -/
theorem NormalizedEnvelope.no_gaps_on_piece_neighborhood {Ω F R w r} (env : NormalizedEnvelope Ω F R w r)
    {b : Space 3} (bi : b ∈ ball (0 : Space 3) r) (level : height b=0) :
    let G := fun j => ballEnvelope 0 r (F j)
    ∃ ρ : ℝ, 0<ρ ∧ ball b ρ ⊆ ball 0 r ∧ ∀ x∈ball b ρ, extremeOn Ω G x →
      ∀ j z, z∈ball b ρ → z∈gapRuling Ω (G j) x → extremeOn Ω G z :=
  env.no_gaps_of_local_bound bi level (env.local_gap_bound bi level)

end AFEquality.Parabolic
