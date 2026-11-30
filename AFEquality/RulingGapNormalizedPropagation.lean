/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapExtremeGridSource
import AFEquality.RulingGapPropagation
import AFEquality.GapLengthRawGerms
import AFEquality.RuledEnvelopeNormalForm

/-! The short rays and first returns in the normalized envelope.
The nonextreme convex-function germs, relative closedness, and full
chord are obtained directly from the mixed-null ball. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter RuledQuadric
open scoped Topology

private theorem unit_step_dist (x : Space 3) (v : Sphere 3) (t : ℝ) : dist (x+t • v.val) x=|t| := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp v.property,mul_one]

theorem NormalizedEnvelope.gap_null_ball {Ω F R w r} (env : NormalizedEnvelope Ω F R w r) :
    GapNullBall Ω (fun j => ballEnvelope 0 r (F j)) 0 R :=
  ⟨by linarith [env.centered.clearance,env.centered.positive],env.open_domain,env.domain_room,
    env.centered.replacement.convex,env.centered.replacement.null _ Subset.rfl isOpen_ball⟩

/-- Short returns. Every oriented entry line at a close extreme has another
extreme in the prescribed short ray. The radius works for every entry
and orientation at once. -/
theorem NormalizedEnvelope.short_extreme_rays {Ω F R w r} (env : NormalizedEnvelope Ω F R w r)
    {b : Space 3} (bi : b ∈ ball (0 : Space 3) r) (level : height b=0) {ℓ : ℝ} (hp : 0<ℓ) (hr : ℓ≤r) :
    let G := fun j => ballEnvelope 0 r (F j)
    ∃ ρ : ℝ, 0<ρ ∧ ball b ρ⊆ball 0 r ∧ ∀ x∈ball b ρ, extremeOn Ω G x →
      ∀ (j : Fin 3) (v : Sphere 3), v.val∈gapFlatSpace Ω (G j) x →
        ∃ t ∈ Ioo 0 ℓ, extremeOn Ω G (x+t • v.val) := by
  let G := fun j => ballEnvelope 0 r (F j)
  let E := {z | extremeOn Ω G z}
  have S := env.gap_null_ball
  have rr : r≤R := by linarith [env.centered.clearance,env.centered.positive]
  have inc : closedBall (0 : Space 3) r⊆Ω := (closedBall_subset_closedBall rr).trans env.domain_room
  have cv (j : Fin 3) : ConvexOn ℝ Ω (G j) := S.convex j
  have rule (j : Fin 3) (z : Space 3) (zi : z∈ball (0 : Space 3) r) (piece : height z=0)
      (d : Space 3) (flat : d∈flatDirectionsOn (closedBall 0 r) (G j) z) : graphRulingDirection j z d := by
    obtain ⟨t,tp,plus,minus,mid⟩ := flat
    exact (env.centered.replacement.ruled.ruling j z
      (env.centered.adapted z (ball_subset_closedBall zi) piece) d).mp ⟨t,tp,inc plus,inc minus,mid⟩
  obtain ⟨d,dp,ret⟩ := short_rays_meet_extreme (E := E) isClosed_closedBall ball_subset_closedBall isOpen_ball
    (fun j => ((cv j).continuousOn env.open_domain).mono inc) (isCompact_singleton (x := b))
    (by rintro x rfl; exact ⟨bi,level⟩) rule ℓ hp
  obtain ⟨c,cp,near⟩ := Metric.isOpen_iff.mp isOpen_ball b bi
  refine ⟨min d c,lt_min dp cp,(ball_subset_ball (min_le_right _ _)).trans near,?_⟩
  intro x xi ex j v flat
  have xr := near ((ball_subset_ball (min_le_right d c)) xi)
  have xd : x∈thickening d ({b} : Set (Space 3)) :=
    mem_thickening_iff.mpr ⟨b,rfl,(mem_ball.mp xi).trans_le (min_le_left _ _)⟩
  apply ret x xd v j (S.inner_line_affinity env.centered.clearance.le xr ex j v flat).1
  intro k t ti ne
  apply S.nonextreme_germs ((ball_subset_ball rr) xr) ex j flat t _ ne k
  rw [unit_step_dist,abs_of_pos ti.1]
  linarith [mem_ball.mp xr,ti.2,env.centered.clearance]

/-- First returns. The first returning point realizes the gap length on its
entry line and has the same intrinsic ruling as its near end. -/
theorem NormalizedEnvelope.first_gap_endpoint {Ω F R w r} (env : NormalizedEnvelope Ω F R w r)
    {b : Space 3} (bi : b ∈ ball (0 : Space 3) r) (level : height b=0) {ℓ : ℝ} (hp : 0<ℓ) (hr : ℓ≤r) :
    let G := fun j => ballEnvelope 0 r (F j)
    ∃ ρ : ℝ, 0<ρ ∧ ball b ρ⊆ball 0 r ∧ ∀ x∈ball b ρ, extremeOn Ω G x →
      ∀ (j : Fin 3) (v : Sphere 3), v.val∈gapFlatSpace Ω (G j) x → ∀ τ : ℝ, 0<τ →
      (∀ t∈Ioo 0 τ, ¬extremeOn Ω G (x+t • v.val)) →
      ∃ q ∈ Ioo 0 ℓ, τ≤q ∧ extremeOn Ω G (x+q • v.val) ∧
        (∀ t∈Ioo 0 q, ¬extremeOn Ω G (x+t • v.val)) ∧
        gapRuling Ω (G j) (x+q • v.val)=gapRuling Ω (G j) x := by
  let G := fun j => ballEnvelope 0 r (F j)
  obtain ⟨ρ,rp,near,returns⟩ := env.short_extreme_rays bi level hp hr
  refine ⟨ρ,rp,near,?_⟩
  intro x xi ex j v flat τ tp missing
  let T := {t : ℝ | extremeOn Ω G (x+t • v.val)}
  have rr : r≤R := by linarith [env.centered.clearance,env.centered.positive]
  have xR := (ball_subset_ball rr) (near xi)
  have room (t) (ti : t ∈ Icc 0 ℓ) : dist (x+t • v.val) x<R-dist x 0 := by
    rw [unit_step_dist,abs_of_nonneg ti.1]
    linarith [ti.2,mem_ball.mp (near xi),env.centered.clearance]
  have nz : v.val≠0 := by intro eq; simpa [eq] using mem_sphere_zero_iff_norm.mp v.property
  obtain ⟨s,si,back⟩ := returns x xi ex j v flat
  obtain ⟨q,qe,qi,tq,gap⟩ := first_extreme_after_initial_gap (T := T) tp
    (disjoint_left.mpr fun {a} ha => missing a ha)
    (env.gap_null_ball.closed_trace xR ex j flat nz isClosed_Icc room) ⟨s,si,back⟩
  refine ⟨q,qi,tq,qe,fun t ht => disjoint_left.mp gap ht,env.gap_null_ball.ruling_at xR ex j ?_ (room q ⟨qi.1.le,qi.2.le⟩)⟩
  apply AffineSubspace.mem_mk'.mpr
  simpa using (gapFlatSpace Ω (G j) x).smul_mem q flat

end AFEquality.Parabolic
