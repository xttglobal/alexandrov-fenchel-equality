/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawSlopes
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Oriented representatives of the ruling directions near an independent
frame. The sign choices and independence are obtained from the
null-ball continuity theorem. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module RuledQuadric
open scoped Topology

def gapFacing (T : Submodule ℝ (Space 3)) (w : Space 3) : Space 3 :=
  let u := (gapUnit T).val
  if dist u w≤dist (-u) w then u else -u

theorem gapFacing_norm (T : Submodule ℝ (Space 3)) (w : Space 3) : ‖gapFacing T w‖=1 := by
  have one := mem_sphere_zero_iff_norm.mp (gapUnit T).property
  simp only [gapFacing]
  split <;> simp [one]

theorem gapFacing_mem {T : Submodule ℝ (Space 3)} (r : finrank ℝ T=1) (w : Space 3) : gapFacing T w∈T := by
  simp only [gapFacing]
  split <;> first | exact gapUnit_mem r | exact T.neg_mem (gapUnit_mem r)

theorem gapFacing_dist (T : Submodule ℝ (Space 3)) (w : Space 3) :
    dist (gapFacing T w) w=min (dist (gapUnit T).val w) (dist (-(gapUnit T).val) w) := by
  simp only [gapFacing]
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

theorem gap_unit_choices {T : Submodule ℝ (Space 3)} (r : finrank ℝ T=1) {u w : Space 3}
    (uu : ‖u‖=1) (wu : ‖w‖=1) (ut : u∈T) (wt : w∈T) : u=w ∨ u= -w := by
  have nz : w≠0 := norm_ne_zero_iff.mp (wu.trans_ne one_ne_zero)
  have gen : ℝ ∙ w=T := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr wt)
    (by rw [r,finrank_span_singleton nz])
  obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp (gen.symm ▸ ut)
  have mag : |c|=1 := by simpa [← eq,norm_smul,wu,Real.norm_eq_abs] using uu
  rcases abs_cases c with p|p
  · left; rw [← eq,show c=1 by linarith [p.1,mag],one_smul]
  · right; have neg : c= -1 := by linarith [p.1,mag]
    rw [← eq,neg,neg_one_smul]

theorem GapNullBall.facing_tendsto {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x∈ball a R) (ex : extremeOn Ω F x) {j : Fin 3} {w : Space 3}
    (wu : ‖w‖=1) (wt : w∈gapFlatSpace Ω (F j) x) :
    Tendsto (fun z => gapFacing (gapFlatSpace Ω (F j) z) w) (𝓝[{z | extremeOn Ω F z}] x) (𝓝 w) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let O := {v : Sphere 3 | dist v.val w<ε ∨ dist (-v.val) w<ε}
  have op : IsOpen O := (isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const).union
    (isOpen_lt (continuous_subtype_val.neg.dist continuous_const) continuous_const)
  have base (v : Sphere 3) (hv : v.val∈gapFlatSpace Ω (F j) x) : v∈O := by
    rcases gap_unit_choices (S.flat_chord hx ex j).1 (mem_sphere_zero_iff_norm.mp v.property) wu hv wt with e|e
    · left; simpa [e] using ep
    · right; simpa [e] using ep
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [S.direction_continuity hx ex j op base,isOpen_ball.mem_nhds hx] with z hz zb ez
  have h := hz ez _ (gapUnit_mem (S.flat_chord zb ez j).1)
  rw [gapFacing_dist]
  exact min_lt_iff.mpr h

end AFEquality.Parabolic

