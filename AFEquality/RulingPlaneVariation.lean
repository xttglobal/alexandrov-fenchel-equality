/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.IndependentGapPagesTrace
import AFEquality.GapDoubleRibbonIncidence

/-! Variation of the tangent plane on any ruling with a distinct partner.
The extreme points supply the variation in both the odd and the double case. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module RuledQuadric

/-- A single plane-variation statement for either kind of base ruling. -/
theorem GapNullBall.ruling_varying_plane {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x ∈ ball a R) (ex : extremeOn Ω F x) (j k : Fin 3)
    (diff : gapFlatSpace Ω (F j) x ≠ gapFlatSpace Ω (F k) x) (δ : ℝ) (dp : 0<δ) :
    ∃ w ∈ ball x δ, w ∈ gapRuling Ω (F j) x ∧ extremeOn Ω F w ∧
      gapTangentPlane Ω F j k w ≠ gapTangentPlane Ω F j k x := by
  obtain ⟨σ,j0,k1⟩ := exists_perm_first_two j k (by rintro rfl; exact diff rfl)
  have pair : gapFlatSpace Ω (F (σ 0)) x ≠ gapFlatSpace Ω (F (σ 1)) x := by rwa [j0,k1]
  by_cases same : gapFlatSpace Ω (F (σ 0)) x=gapFlatSpace Ω (F (σ 2)) x
  · let τ := (Equiv.swap (0:Fin 3) 1).trans σ
    have t0 : τ 0=σ 1 := by simp [τ]
    have t1 : τ 1=σ 0 := by simp [τ]
    have t2 : τ 2=σ 2 := by simp [τ,Equiv.swap_apply_of_ne_of_ne (by decide : (2:Fin 3)≠0) (by decide : (2:Fin 3)≠1)]
    have vary := S.varying_plane_of_aligned_sweep hx ex τ (by rwa [t1,t2]) (by rwa [t1,t0])
      (fun j k ne H span aligned => S.tangent_plane_of_aligned hx ex j k ne H span aligned) δ dp
    simpa only [t1,t0,j0,k1] using vary
  · simpa only [j0,k1] using S.odd_ruling_varying_plane hx ex σ pair same dp

/-- The extreme trace of every entry ruling has no isolated extreme point. -/
theorem GapNullBall.ruling_accumulation {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x ∈ ball a R) (ex : extremeOn Ω F x) (j : Fin 3) :
    x ∈ closure (({y | extremeOn Ω F y} ∩ (gapRuling Ω (F j) x : Set (Space 3))) \ {x}) := by
  have domain := S.contains (ball_subset_closedBall hx)
  obtain ⟨k,diff⟩ : ∃ k, gapFlatSpace Ω (F j) x ≠ gapFlatSpace Ω (F k) x := by
    by_contra! all
    let I := (Finset.univ : Finset (Fin 3))
    let V := gapFlatSpace Ω (∑ k ∈ I,F k) x
    have le : gapFlatSpace Ω (F j) x ≤ V := by
      intro v hv
      apply Submodule.subset_span
      apply (flatDirectionsOn_sum S.open_domain (S.convex j).1 domain F S.convex I v).mpr
      intro k _
      rw [← gapFlatSpace_coe S.open_domain (S.convex k) domain,← all k]
      exact hv
    have bound := ex I Finset.univ_nonempty
    change finrank ℝ V+I.card ≤ 3 at bound
    have dim := Submodule.finrank_mono le
    rw [(S.flat_chord hx ex j).1] at dim
    simp only [I,Finset.card_univ,Fintype.card_fin] at bound
    omega
  apply Metric.mem_closure_iff.mpr
  intro δ dp
  obtain ⟨w,near,line,ext,changePlane⟩ := S.ruling_varying_plane hx ex j k diff δ dp
  refine ⟨w,⟨⟨ext,line⟩,?_⟩,(dist_comm w x) ▸ mem_ball.mp near⟩
  exact fun eq => changePlane (congrArg (gapTangentPlane Ω F j k) (mem_singleton_iff.mp eq))

end AFEquality.Parabolic
