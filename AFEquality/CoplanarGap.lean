/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CoplanarGapDisk
import AFEquality.CoplanarGapRibbon
import AFEquality.PlaneFluxRaw

/-! At a null extreme with three distinct coplanar flat lines,
every oriented ruling has other extreme points arbitrarily close to its origin. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module RuledQuadric

theorem GapNullBall.coplanar_ruling_half_interval {Ω F a R} (S : GapNullBall Ω F a R)
    {x : Space 3} (hx : x ∈ ball a R) (ex : extremeOn Ω F x)
    (distinct : Function.Injective (fun l => gapFlatSpace Ω (F l) x))
    {H : Submodule ℝ (Space 3)} (rank : finrank ℝ H = 2)
    (coplanar : ∀ l, gapFlatSpace Ω (F l) x ≤ H)
    (j : Fin 3) {v : Space 3} (nv : v ≠ 0) (vd : v ∈ gapFlatSpace Ω (F j) x)
    {η : ℝ} (ηp : 0 < η) : ∃ t ∈ Ioo (0 : ℝ) η, extremeOn Ω F (x + t • v) := by
  by_contra missing
  have gap (t : ℝ) (ht : t ∈ Ioo 0 η) : ¬extremeOn Ω F (x + t • v) :=
    fun h => missing ⟨t, ht, h⟩
  let σ := Equiv.swap (1 : Fin 3) j
  let i := σ 0
  let k := σ 2
  have mid : σ 1 = j := Equiv.swap_apply_left _ _
  have ij : i ≠ j := mid ▸ (σ.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  have kj : k ≠ j := mid ▸ (σ.injective.ne (by decide : (2 : Fin 3) ≠ 1))
  have ik : i ≠ k := σ.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  let T := fun l => gapFlatSpace Ω (F l) x
  have one (l) : finrank ℝ (T l) = 1 := (S.flat_chord hx ex l).1
  have fill {l m : Fin 3} (lm : l ≠ m) : T l ⊔ T m = H :=
    (two_lines_fill_plane (one l) (one m) (distinct.ne lm) rank.le (coplanar l) (coplanar m)).1
  have gen {l : Fin 3} {b : Space 3} (nz : b ≠ 0) (mem : b ∈ T l) : ℝ ∙ b = T l :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr mem)
      (by rw [finrank_span_singleton nz, one l])
  have partners : v ∈ T i ⊔ T k := (fill ik).symm ▸ coplanar j vd
  obtain ⟨u, ui, w, wk, sum⟩ := Submodule.mem_sup.mp partners
  have nonzero {l : Fin 3} (lj : l ≠ j) (mem : v ∈ T l) : False :=
    distinct.ne lj ((gen nv mem).symm.trans (gen nv vd))
  have nu : u ≠ 0 := by
    rintro rfl
    rw [zero_add] at sum
    exact nonzero kj (sum ▸ wk)
  have nw : w ≠ 0 := by
    rintro rfl
    rw [add_zero] at sum
    exact nonzero ij (sum ▸ ui)
  have ribbon {l m : Fin 3} (lm : l ≠ m) {d b : Space 3} (dn : d ≠ 0) (dl : d ∈ T l)
      (bn : b ≠ 0) (bm : b ∈ T m) {h : ℝ} (hp : 0 < h)
      (g : ∀ t ∈ Ioo (0 : ℝ) h, ¬extremeOn Ω F (x + t • d)) :
      ∃ ε > 0, ∀ s t : ℝ, |s| < ε → t ∈ Ioo 0 ε →
        gapFlatSpace Ω (F m) (x + s • b + t • d) = H := by
    simpa only [← fill lm] using S.coplanar_gap_ribbon hx ex (distinct.ne lm) dn dl bn bm hp g
  -- A positive ray on either partner is inside the other partner's ribbon.
  have transfer {l : Fin 3} (lj : l ≠ j) {b c : Space 3} (bn : b ≠ 0) (bl : b ∈ T l)
      (sum' : c + b = v) :
      ∃ h > 0, ∀ t ∈ Ioo (0 : ℝ) h, ¬extremeOn Ω F (x + t • c) := by
    obtain ⟨ε, ep, on⟩ := ribbon lj.symm nv vd bn bl ηp gap
    let room := R - dist x a
    have rp : 0 < room := sub_pos.mpr (mem_ball.mp hx)
    let h := min ε (room / (‖c‖ + 1))
    have cp : 0 < ‖c‖ + 1 := by positivity
    refine ⟨h, lt_min ep (div_pos rp cp), ?_⟩
    intro t ht ey
    have small := ht.2.trans_le (min_le_left ε (room / (‖c‖ + 1)))
    have onPlane := on (-t) t (by simpa [abs_of_pos ht.1] using small) ⟨ht.1, small⟩
    have re : x + (-t) • b + t • v = x + t • c := by rw [← sum']; module
    rw [re] at onPlane
    have close : dist (x + t • c) x < room := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
      linarith [(lt_div_iff₀ cp).mp (ht.2.trans_le (min_le_right ..)), ht.1]
    have here : x + t • c ∈ ball a R := (dist_triangle _ x a).trans_lt (by dsimp [room] at close; linarith)
    have line := (S.flat_chord here ey l).1
    rw [onPlane, rank] at line
    contradiction
  obtain ⟨h₁, p₁, gap₁⟩ := transfer kj nw wk sum
  obtain ⟨h₂, p₂, gap₂⟩ := transfer ij nu ui ((add_comm w u).trans sum)
  obtain ⟨ε₁, e₁, left⟩ := ribbon ij nu ui nv vd p₁ gap₁
  obtain ⟨ε₂, e₂, right⟩ := ribbon kj nw wk nv vd p₂ gap₂
  let ρ := min (min ε₁ ε₂) (R - dist x a)
  have rp : 0 < ρ := lt_min (lt_min e₁ e₂) (sub_pos.mpr (mem_ball.mp hx))
  have l₁ : ρ ≤ ε₁ := (min_le_left ..).trans (min_le_left ..)
  have l₂ : ρ ≤ ε₂ := (min_le_left ..).trans (min_le_right ..)
  have axis (y : Space 3) (hy : y ∈ ball x ρ) (on : y-x ∈ ℝ ∙ v) : gapFlatSpace Ω (F j) y ≤ H := by
    rw [gen nv vd] at on
    have line : y ∈ gapRuling Ω (F j) x := AffineSubspace.mem_mk'.mpr on
    rw [((S.flat_chord hx ex j).2.choose_spec y line ((mem_ball.mp hy).trans_le (min_le_right ..))).1]
    exact coplanar j
  have disk := coplanar_gap_disk sum (H := H) (by rw [gen nv vd, gen nu ui, fill ij.symm])
    (fun y => gapFlatSpace Ω (F j) y ≤ H) rp axis
    (fun s t hs ht => (left s t (hs.trans_le l₁) ⟨ht.1, ht.2.trans_le l₁⟩).le)
    (fun s t hs ht => (right s t (hs.trans_le l₂) ⟨ht.1, ht.2.trans_le l₂⟩).le)
  exact S.exclude_tangential_plane hx ex σ H rank (distinct.ne ik) (mid.symm ▸ disk)

end AFEquality.Parabolic
