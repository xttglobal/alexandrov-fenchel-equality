/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.OneEndedRibbonGeometry

/-! Two one-sided rectangles cover a relative disk when their transverse
directions add up to the common edge direction. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module

theorem coplanar_gap_disk {x v u w : Space 3} (sum : u + w = v)
    {H : Submodule ℝ (Space 3)} (span : H = (ℝ ∙ v) ⊔ (ℝ ∙ u))
    (P : Space 3 → Prop) {ρ : ℝ} (rp : 0 < ρ)
    (axis : ∀ y ∈ ball x ρ, y - x ∈ ℝ ∙ v → P y)
    (left : ∀ s t : ℝ, |s| < ρ → t ∈ Ioo 0 ρ → P (x + s • v + t • u))
    (right : ∀ s t : ℝ, |s| < ρ → t ∈ Ioo 0 ρ → P (x + s • v + t • w)) :
    ∃ δ > 0, ∀ y ∈ ball x δ, y - x ∈ H → P y := by
  have scaled : H = (ℝ ∙ (ρ • v)) ⊔ (ℝ ∙ (ρ • u)) := by
    simpa only [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr rp.ne')] using span
  obtain ⟨δ, dp, coords⟩ := small_plane_coordinates (ρ • v) (ρ • u) H scaled
  refine ⟨min δ ρ, lt_min dp rp, ?_⟩
  intro y hy inH
  obtain ⟨s, t, hs, ht, eq⟩ := coords (y-x) inH ((mem_ball_iff_norm.mp hy).trans_le (min_le_left ..))
  rw [smul_smul, smul_smul] at eq
  have posEq : x + (s*ρ) • v + (t*ρ) • u = y := by rw [add_assoc, eq, add_sub_cancel]
  have sb : |s*ρ| < ρ/4 := by rw [abs_mul, abs_of_pos rp]; linarith [mul_lt_mul_of_pos_right hs rp]
  have tb : |t*ρ| < ρ/4 := by rw [abs_mul, abs_of_pos rp]; linarith [mul_lt_mul_of_pos_right ht rp]
  rcases lt_trichotomy 0 (t*ρ) with pos | zero | neg
  · exact posEq ▸ left _ _ (by linarith) ⟨pos, by linarith [le_abs_self (t*ρ)]⟩
  · rw [← zero, zero_smul, add_zero] at eq
    exact axis y (ball_subset_ball (min_le_right ..) hy)
      (eq ▸ (ℝ ∙ v).smul_mem (s*ρ) (Submodule.mem_span_singleton_self v))
  · have wEq : w = v - u := by rw [← sum]; abel
    have negEq : x + (s*ρ+t*ρ) • v + (-(t*ρ)) • w = y := by
      rw [← posEq, wEq]
      module
    have bound : |s*ρ+t*ρ| < ρ := by linarith [abs_add_le (s*ρ) (t*ρ)]
    exact negEq ▸ right _ _ bound ⟨neg_pos.mpr neg, by linarith [neg_le_abs (t*ρ)]⟩

end AFEquality.Parabolic
