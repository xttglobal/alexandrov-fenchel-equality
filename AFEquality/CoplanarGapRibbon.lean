/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.IndependentGapPagesInterior

/-! One-ended partner ribbons with arbitrary nonzero generators of the two rulings.
The rectangle is parametrized by the original generators. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module RuledQuadric

theorem GapNullBall.coplanar_gap_ribbon {Ω F a R} (S : GapNullBall Ω F a R)
    {x : Space 3} (hx : x ∈ ball a R) (ex : extremeOn Ω F x) {j k : Fin 3}
    (diff : gapFlatSpace Ω (F j) x ≠ gapFlatSpace Ω (F k) x) {v u : Space 3}
    (nv : v ≠ 0) (vd : v ∈ gapFlatSpace Ω (F j) x)
    (nu : u ≠ 0) (ud : u ∈ gapFlatSpace Ω (F k) x)
    {η : ℝ} (ηp : 0 < η) (gap : ∀ t ∈ Ioo (0 : ℝ) η, ¬extremeOn Ω F (x + t • v)) :
    ∃ ε > 0, ∀ s t : ℝ, |s| < ε → t ∈ Ioo 0 ε →
      gapFlatSpace Ω (F k) (x + s • u + t • v) =
        gapFlatSpace Ω (F j) x ⊔ gapFlatSpace Ω (F k) x := by
  let d := ‖v‖⁻¹ • v
  let e := ‖u‖⁻¹ • u
  have vp : 0 < ‖v‖ := norm_pos_iff.mpr nv
  have up : 0 < ‖u‖ := norm_pos_iff.mpr nu
  have du : ‖d‖ = 1 := by simp [d, norm_smul, Real.norm_of_nonneg (inv_pos.mpr vp).le, vp.ne']
  have eu : ‖e‖ = 1 := by simp [e, norm_smul, Real.norm_of_nonneg (inv_pos.mpr up).le, up.ne']
  let room := R - dist x a
  have roomp : 0 < room := sub_pos.mpr (mem_ball.mp hx)
  let h := min (η * ‖v‖) room / 2
  let r := room / 2
  have hp : 0 < h := half_pos (lt_min (mul_pos ηp vp) roomp)
  have rp : 0 < r := half_pos roomp
  have hr : h < room := (half_lt_self (lt_min (mul_pos ηp vp) roomp)).trans_le (min_le_right ..)
  have hη : h < η * ‖v‖ := (half_lt_self (lt_min (mul_pos ηp vp) roomp)).trans_le (min_le_left ..)
  have gd (t : ℝ) (ht : t ∈ Ioo 0 h) : ¬extremeOn Ω F (x + t • d) := by
    simpa only [d, smul_smul, ← div_eq_mul_inv] using
      gap (t / ‖v‖) ⟨div_pos ht.1 vp, (div_lt_iff₀ vp).mpr (ht.2.trans hη)⟩
  let ε := min ((r / 2) / ‖u‖) ((h / 2) / ‖v‖)
  refine ⟨ε, lt_min (div_pos (half_pos rp) up) (div_pos (half_pos hp) vp), ?_⟩
  intro s t hs ht
  have bs : |s * ‖u‖| < r / 2 := by
    rw [abs_mul, abs_of_pos up]
    exact (lt_div_iff₀ up).mp (hs.trans_le (min_le_left ..))
  have bt : t * ‖v‖ ∈ Ioo 0 (h / 2) :=
    ⟨mul_pos ht.1 vp, (lt_div_iff₀ vp).mp (ht.2.trans_le (min_le_right ..))⟩
  have jk : j ≠ k := by rintro rfl; exact diff rfl
  have eq := S.independent_gap_ribbon hx ex jk diff du ((gapFlatSpace Ω (F j) x).smul_mem _ vd)
    eu ((gapFlatSpace Ω (F k) x).smul_mem _ ud) hp rp hr (half_lt_self roomp) gd bs bt
  simpa only [gapRuling, gapTangentPlane, AffineSubspace.direction_mk', e, d, smul_smul,
    mul_assoc, mul_inv_cancel₀ up.ne', mul_inv_cancel₀ vp.ne', mul_one] using
    congrArg AffineSubspace.direction eq

end AFEquality.Parabolic
