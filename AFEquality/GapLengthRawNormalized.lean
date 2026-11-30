/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawLocalBound

/-! Specialization to the envelope at a marked point. Its existing pair
and short-ray theorems supply the field labels and all return lengths. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric RuledQuadric

theorem NormalizedEnvelope.local_gap_bound_of_variation {Ω F R w r} (env : NormalizedEnvelope Ω F R w r)
    {b : Space 3} (bi : b∈ball (0 : Space 3) r) (level : height b=0)
    (vary : GapRulingPlaneVariation) :
    localRulingGapBound Ω (fun j => ballEnvelope 0 r (F j)) b := by
  let G := fun j => ballEnvelope 0 r (F j)
  have marked := env.centered.adapted b (ball_subset_closedBall bi) level
  have base := env.centered.replacement.ruled.extreme b marked
  obtain ⟨t,tp,room,labels⟩ := env.envelope_pair b marked
  let s := t/2
  have sp : 0<s := half_pos tp
  have inside : closedBall b s ⊆ ball (0 : Space 3) R := (closedBall_subset_ball (half_lt_self tp)).trans room
  let S : GapNullBall Ω G b s := ⟨sp,env.open_domain,inside.trans (ball_subset_closedBall.trans env.domain_room),
    env.centered.replacement.convex,env.centered.replacement.null _ (ball_subset_closedBall.trans inside) isOpen_ball⟩
  let W : GapRulingWindow S := ⟨Equiv.refl _,s/16,by positivity,le_rfl,fun x hx =>
    labels x (ball_subset_ball (by dsimp [s]; linarith : s/16≤t) hx)⟩
  apply W.uniform_local_gap_bound base vary env.centered.positive
  intro ℓ hp hr
  obtain ⟨c,cp,_,returns⟩ := env.short_extreme_rays bi level hp hr
  exact ⟨c,cp,returns⟩

end AFEquality.Parabolic
