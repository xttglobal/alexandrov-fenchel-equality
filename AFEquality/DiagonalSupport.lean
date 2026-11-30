/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChartLowerSupport
import AFEquality.EnvelopePositiveMass

/-! Both support inclusions for the surface area measure of an arbitrary
compact convex body, via the boundary envelope in a hemisphere chart. -/

noncomputable section
namespace AFEquality
open Set Metric MeasureTheory Extrusion

theorem diagonal_slope_volume_pos {n : ℕ} [NeZero n] {φ : Space n → ℝ} (hf : ConvexOn ℝ univ φ)
    {x : Space n} (he : x ∈ functionExtremePoints (fun _ : Fin n => φ)) {r : ℝ} (hr : 0 < r) :
    0 < volume (euclideanSlopes φ (ball x r)) := by
  apply bot_lt_iff_ne_bot.mpr
  intro hz
  obtain ⟨d,hd,ne⟩ := exists_flat_direction_of_zero_slopes hf hr (mem_ball_self hr) hz
  let g : Space n → ℝ := ∑ _ : Fin n, φ
  have hg : d ∈ symmetricFlatDirections g x := by
    obtain ⟨s,hs,e⟩ := hd
    refine ⟨s,hs,?_⟩
    simp only [g,Finset.sum_apply,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Pi.smul_apply,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply]
    linear_combination (n:ℝ) * e
  let V := Submodule.span ℝ (symmetricFlatDirections g x)
  have positive : 1 ≤ Module.finrank ℝ V := by
    apply Submodule.one_le_finrank_iff.mpr
    intro eq
    have mem : d ∈ V := Submodule.subset_span hg
    rw [eq] at mem
    exact ne mem
  have bound := he Finset.univ Finset.univ_nonempty
  change Module.finrank ℝ V + (Finset.univ : Finset (Fin n)).card ≤ n at bound
  simp only [Finset.card_univ,Fintype.card_fin] at bound
  omega

/-- The repeated tuple satisfies the Schneider support identity in every ambient
dimension at least two, also when the body is not full-dimensional. -/
theorem schneiderFor_repeated {m : ℕ} (K : Body (m+2)) :
    SchneiderFor (fun _ : Fin (m+1) => K) := by
  apply schneider_of_chart_mass_lower
  intro R i
  dsimp only
  intro x he r hr
  let P := Orthogonal.body R K
  let φ := chartFunction i P
  let D := ball x r
  change 0 < mixedMongeAmpereMass univ D (fun _ : Fin (m+1) => φ)
  rw [mixed_chart_measure_open i (fun _ : Fin (m+1) => P) isOpen_ball,Measure.real,
    ← diagonal_chart_measure_open i P isOpen_ball]
  have hp := diagonal_slope_volume_pos (convexOn_chartFunction i P) he hr
  have compact := compact_euclideanSlopes (convexOn_chartFunction i P) (isCompact_closedBall x r)
  have sub : euclideanSlopes φ D ⊆ euclideanSlopes φ (closedBall x r) := by
    rintro v ⟨z,hz,hp⟩
    exact ⟨z,ball_subset_closedBall hz,hp⟩
  exact ENNReal.toReal_pos hp.ne' ((measure_mono sub).trans_lt compact.measure_lt_top).ne

end AFEquality
