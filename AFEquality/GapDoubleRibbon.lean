/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapDoubleRibbonIncidence
import AFEquality.AlignedRulingPlane

/-! A double ruling in a null ball has arbitrarily close extreme points with a
different tangent plane. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module RuledQuadric

theorem GapNullBall.double_ruling_varying_plane {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x∈ball a R) (ex : extremeOn Ω F x) (σ : Equiv.Perm (Fin 3))
    (same : gapFlatSpace Ω (F (σ 1)) x=gapFlatSpace Ω (F (σ 2)) x)
    (diff : gapFlatSpace Ω (F (σ 1)) x≠gapFlatSpace Ω (F (σ 0)) x)
    (δ : ℝ) (dp : 0<δ) :
    ∃ w ∈ ball x δ, w∈gapRuling Ω (F (σ 1)) x ∧ extremeOn Ω F w ∧
      gapTangentPlane Ω F (σ 1) (σ 0) w ≠ gapTangentPlane Ω F (σ 1) (σ 0) x :=
  S.varying_plane_of_aligned_sweep hx ex σ same diff
    (fun j k different H span aligned => S.tangent_plane_of_aligned hx ex j k different H span aligned) δ dp

theorem GapNullBall.double_ruling_not_isolated {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x∈ball a R) (ex : extremeOn Ω F x) (σ : Equiv.Perm (Fin 3))
    (same : gapFlatSpace Ω (F (σ 1)) x=gapFlatSpace Ω (F (σ 2)) x)
    (diff : gapFlatSpace Ω (F (σ 1)) x≠gapFlatSpace Ω (F (σ 0)) x) :
    x∈closure (({y | extremeOn Ω F y} ∩ (gapRuling Ω (F (σ 1)) x : Set (Space 3))) \ {x}) := by
  apply Metric.mem_closure_iff.mpr
  intro δ pos
  obtain ⟨w,near,line,ext,varies⟩ := S.double_ruling_varying_plane hx ex σ same diff δ pos
  exact ⟨w,⟨⟨ext,line⟩,fun h => varies (congrArg (gapTangentPlane Ω F (σ 1) (σ 0)) (Set.mem_singleton_iff.mp h))⟩,(dist_comm w x) ▸ mem_ball.mp near⟩

end AFEquality.Parabolic
