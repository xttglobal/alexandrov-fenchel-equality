/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapNormalizedPropagation

/-! The neighborhood with no gaps at a marked point. The only
input is the uniform lower bound on a gap with a nearby extreme end.
The short returns and closed traces are consequences of the
mixed-null normalized envelope. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric RuledQuadric
open scoped Topology

/-- The geometric conclusion of the gap-length bound, restricted to a
neighborhood of one piece point. The radius and the lower bound are
independent of the starting point, entry, and orientation. -/
def localRulingGapBound (Ω : Set (Space 3)) (G : Fin 3 → Space 3 → ℝ) (b : Space 3) : Prop :=
  ∃ a h : ℝ, 0<a ∧ 0<h ∧ ∀ x∈ball b a, extremeOn Ω G x → ∀ (j : Fin 3) (v : Sphere 3),
    v.val∈gapFlatSpace Ω (G j) x → (∃ ε : ℝ, 0<ε ∧ ∀ t∈Ioo 0 ε, ¬extremeOn Ω G (x+t • v.val)) →
    ∀ t∈Ioo 0 h, ¬extremeOn Ω G (x+t • v.val)

/-- Every point in the same neighborhood on any intrinsic entry line of
an extreme point is extreme. -/
theorem NormalizedEnvelope.no_gaps_of_local_bound {Ω F R w r} (env : NormalizedEnvelope Ω F R w r)
    {b : Space 3} (bi : b∈ball (0 : Space 3) r) (level : height b=0)
    (bound : localRulingGapBound Ω (fun j => ballEnvelope 0 r (F j)) b) :
    let G := fun j => ballEnvelope 0 r (F j)
    ∃ ρ : ℝ, 0<ρ ∧ ball b ρ⊆ball 0 r ∧ ∀ x∈ball b ρ, extremeOn Ω G x →
      ∀ j z, z∈ball b ρ → z∈gapRuling Ω (G j) x → extremeOn Ω G z := by
  let G := fun j => ballEnvelope 0 r (F j)
  obtain ⟨a,h,ap,hp,avoid⟩ := bound
  let ℓ := min h r
  have lp : 0<ℓ := lt_min hp env.centered.positive
  obtain ⟨c,cp,near,returns⟩ := env.short_extreme_rays bi level lp (min_le_right h r)
  let ρ := min a (min c r)/4
  have rp : 0<ρ := div_pos (lt_min ap (lt_min cp env.centered.positive)) (by norm_num)
  have ra : 4*ρ≤a := by dsimp [ρ]; linarith [min_le_left a (min c r)]
  have rc : 4*ρ≤c := by dsimp [ρ]; linarith [(min_le_right a (min c r)).trans (min_le_left c r)]
  have rr : 4*ρ≤r := by dsimp [ρ]; linarith [(min_le_right a (min c r)).trans (min_le_right c r)]
  have inN : ball b ρ ⊆ ball 0 r := (ball_subset_ball (by linarith : ρ≤c)).trans near
  refine ⟨ρ,rp,inN,?_⟩
  intro x xi ex j z zi zl
  by_cases same : z=x
  · simpa [same] using ex
  have nz : z-x≠0 := sub_ne_zero.mpr same
  let q := ‖z-x‖
  have qp : 0<q := norm_pos_iff.mpr nz
  let v : Sphere 3 := ⟨q⁻¹ • (z-x),mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr qp)]
    exact inv_mul_cancel₀ qp.ne')⟩
  have endpt : x+q • v.val=z := by
    change x+q • (q⁻¹ • (z-x))=z
    rw [smul_smul,mul_inv_cancel₀ qp.ne',one_smul,add_sub_cancel]
  let T := {t : ℝ | extremeOn Ω G (x+t • v.val)}
  have dir : v.val∈gapFlatSpace Ω (G j) x :=
    (gapFlatSpace Ω (G j) x).smul_mem _ (AffineSubspace.mem_mk'.mp zl)
  have qtwo : q<2*ρ := by
    change ‖z-x‖<2*ρ
    rw [← dist_eq_norm]
    linarith [dist_triangle z b x,mem_ball.mp zi,dist_comm b x,mem_ball.mp xi]
  have xR : x∈ball (0 : Space 3) R := (ball_subset_ball (by linarith [env.centered.clearance] : r≤R)) (inN xi)
  have distance (t : ℝ) : dist (x+t • v.val) x=|t| := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp v.property,mul_one]
  have room t (ti : t∈Icc 0 q) : dist (x+t • v.val) x<R-dist x 0 := by
    rw [distance,abs_of_nonneg ti.1]
    linarith [mem_ball.mp (inN xi),env.centered.clearance,ti.2]
  have direction t (ti : t∈Icc 0 q) : v.val∈gapFlatSpace Ω (G j) (x+t • v.val) := by
    have onLine : x+t • v.val∈gapRuling Ω (G j) x := AffineSubspace.mem_mk'.mpr
      (by simpa using (gapFlatSpace Ω (G j) x).smul_mem t dir)
    obtain ⟨_,p,all⟩ := env.gap_null_ball.flat_chord xR ex j
    rw [(all _ onLine (room t ti)).1]
    exact dir
  have close t (ti : t∈Icc 0 q) : dist (x+t • v.val) b<3*ρ := by
    have triangle := dist_triangle (x+t • v.val) x b
    rw [distance,abs_of_nonneg ti.1] at triangle
    linarith [ti.2,mem_ball.mp xi]
  have shift (t s : ℝ) : (x+t • v.val)+s • v.val=x+(t+s) • v.val := by module
  have unit_ne : v.val≠0 := by intro eq; simpa [eq] using mem_sphere_zero_iff_norm.mp v.property
  have final : q∈T := by
    apply line_no_gap_of_two_scales (h := ℓ) qp.le (by simpa [T] using ex)
      (env.gap_null_ball.closed_trace xR ex j dir unit_ne isClosed_Icc room)
    · intro t ti te
      have ci : t∈Icc 0 q := ⟨ti.1,ti.2.le⟩
      obtain ⟨s,si,se⟩ := returns (x+t • v.val)
        (mem_ball.mpr ((close t ci).trans_le (by linarith))) te j v (direction t ci)
      refine ⟨s,si,?_⟩
      change extremeOn Ω G (x+(t+s) • v.val)
      rwa [← shift]
    · rintro t ti te ⟨ε,ep,miss⟩ s si
      have ci : t∈Icc 0 q := ⟨ti.1,ti.2.le⟩
      have gone := avoid (x+t • v.val) (mem_ball.mpr ((close t ci).trans_le (by linarith))) te j v
        (direction t ci) ⟨ε,ep,fun u hu => by rw [shift]; exact miss u hu⟩ s
        ⟨si.1,si.2.trans_le (min_le_left _ _)⟩
      simpa only [T,mem_setOf_eq,← shift] using gone
  change extremeOn Ω G (x+q • v.val) at final
  rwa [endpt] at final

end AFEquality.Parabolic
