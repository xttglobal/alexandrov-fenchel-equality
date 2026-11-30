/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.IsolatedRulingPlane
import AFEquality.PlaneFluxRaw

/-! Every extreme point on an odd base ruling is an
accumulation point of other extreme points on that same ruling. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric RuledQuadric

theorem GapNullBall.odd_ruling_accumulation {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x ∈ ball a R) (ex : extremeOn Ω F x) (σ : Equiv.Perm (Fin 3))
    (first : gapFlatSpace Ω (F (σ 0)) x ≠ gapFlatSpace Ω (F (σ 1)) x)
    (second : gapFlatSpace Ω (F (σ 0)) x ≠ gapFlatSpace Ω (F (σ 2)) x) :
    x ∈ closure (({y | extremeOn Ω F y} ∩ (gapRuling Ω (F (σ 0)) x : Set (Space 3))) \ {x}) := by
  by_contra isolated
  obtain ⟨dim,tangent⟩ := S.tangent_plane_of_isolated hx ex (σ 0) (σ 1) first isolated
  exact S.exclude_tangential_plane hx ex σ _ dim second tangent

end AFEquality.Parabolic
