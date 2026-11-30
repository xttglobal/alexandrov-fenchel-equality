/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.DistinctRulingNeighborhood
import AFEquality.CoplanarGap
import AFEquality.IndependentGapPages

/-! In the original convexity domain, a null extreme
point with pairwise distinct flat lines has an open ball in which each
ruling of each extreme point consists entirely of extreme points. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module RuledQuadric

theorem GapNullBall.distinct_rulings_no_gaps {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x ∈ ball a R) (ex : extremeOn Ω F x)
    (distinct : Function.Injective (fun j => gapFlatSpace Ω (F j) x)) :
    ∃ ε>0, ε≤(R-dist x a)/4 ∧ ∀ y∈ball x ε, extremeOn Ω F y → ∀ j : Fin 3,
      ∀ z∈ball x ε, z∈gapRuling Ω (F j) y → extremeOn Ω F z := by
  apply S.no_gap_of_half_interval_returns hx ex distinct
  intro b hb eb inj j v vj nz η pos
  rcases S.independent_or_coplanar hb eb inj with independent | ⟨H,dim,coplanar⟩
  · let d (k : Fin 3) := (gapUnit (gapFlatSpace Ω (F k) b)).val
    have unit (k) : ‖d k‖=1 := mem_sphere_zero_iff_norm.mp (gapUnit (gapFlatSpace Ω (F k) b)).property
    have flat (k) : d k ∈ gapFlatSpace Ω (F k) b := gapUnit_mem (S.flat_chord hb eb k).1
    have length := norm_pos_iff.mpr nz
    let e := ‖v‖⁻¹ • v
    have eu : ‖e‖=1 := by
      change ‖‖v‖⁻¹ • v‖=1
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),inv_mul_cancel₀ length.ne']
    obtain ⟨t,ht,back⟩ := S.independent_ruling_returns hb eb d unit flat independent j e eu
      ((gapFlatSpace Ω (F j) b).smul_mem _ vj) (mul_pos pos length)
    refine ⟨t/‖v‖,⟨div_pos ht.1 length,(div_lt_iff₀ length).mpr ht.2⟩,?_⟩
    simpa only [e,smul_smul,div_eq_mul_inv] using back
  · exact S.coplanar_ruling_half_interval hb eb inj dim coplanar j nz vj pos

end AFEquality.Parabolic
