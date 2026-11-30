/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.LowWallChords
import AFEquality.EnvelopeBoxAssignment

/-! A low full chord cannot be affine for both ruling families.
This is the contradiction for common edges of a wall. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter
open scoped Topology

theorem swap_gridPoint (s t : ℝ) : swapHorizontal (gridPoint s t)=gridPoint t s := by
  ext j; fin_cases j
  · change gridPoint s t 1=gridPoint t s 0; simp [gridPoint]
  · change gridPoint s t 0=gridPoint t s 1; simp [gridPoint]
  · change gridPoint s t 2=gridPoint t s 2; simp [gridPoint,mul_comm]

theorem swap_height (z : Space 3) : height (swapHorizontal z)=height z := by
  simp only [height,(swap_coord z).1,(swap_coord z).2.1,(swap_coord z).2.2,mul_comm]

theorem swap_odd_rulings {N : Set (Space 3)} {u : Space 3 → ℝ}
    (odd : ∀ s : ℝ, ∃ a b : ℝ, ∀ t, gridPoint s t ∈ N → u (gridPoint s t)=a*t+b)
    (uflat : ∀ z ∈ N, height z=0 → ∀ d : Space 3,
      (∀ᶠ t : ℝ in 𝓝 0, u (z+t • d)+u (z-t • d)=2*u z) → d 0=0) :
    let e := swapHorizontal
    affineOnDoubleRulings (e ⁻¹' N) (u ∘ e) ∧ doubleRulingFlats (e ⁻¹' N) (u ∘ e) := by
  intro e
  constructor
  · intro t
    obtain ⟨a,b,h⟩ := odd t
    refine ⟨a,b,fun s hs => ?_⟩
    change swapHorizontal (gridPoint s t) ∈ N at hs
    change u (swapHorizontal (gridPoint s t))=a*s+b
    rw [swap_gridPoint] at hs ⊢
    exact h s hs
  · intro x hx hz d hd
    apply uflat (e x) hx ((swap_height x).trans hz) (e d)
    filter_upwards [hd] with s he
    change u (e (x+s • d))+u (e (x-s • d))=2*u (e x) at he
    simpa only [map_add,map_sub,map_smul] using he

theorem swap_chart_contact {Ω : Set (Space 3)} {u : Space 3 → ℝ} {Q : Space 3 →L[ℝ] ℝ} {x : Space 3}
    (h : x ∈ contactSet Ω u Q) :
    let e := swapHorizontal
    e x ∈ contactSet (e ⁻¹' Ω) (u ∘ e) (Q.comp e.toContinuousLinearMap) := by
  intro e
  refine ⟨?_,fun z hz => ?_⟩
  · change e (e x) ∈ Ω; rw [swap_twice]; exact h.1
  · change u (e (e x))+Q (e (z-e x)) ≤ u (e z)
    rw [map_sub,swap_twice]
    exact h.2 (e z) hz

theorem no_shared_low_chord {Ω N : Set (Space 3)} (inc : N ⊆ Ω) {f u : Space 3 → ℝ}
    (fc : ConvexOn ℝ Ω f) (uc : ConvexOn ℝ Ω u) (aff : affineOnDoubleRulings N f)
    (flat : doubleRulingFlats N f)
    (odd : ∀ s : ℝ, ∃ a b : ℝ, ∀ t, gridPoint s t ∈ N → u (gridPoint s t)=a*t+b)
    (uflat : ∀ z ∈ N, height z=0 → ∀ d : Space 3,
      (∀ᶠ t : ℝ in 𝓝 0, u (z+t • d)+u (z-t • d)=2*u z) → d 0=0)
    (p v : Space 3) (unit : ‖v‖=1) {T : ℝ} (pos : 0 < T) (cap : T ≤ 1)
    (s0 : |p 0| ≤ 8*T) (s1 : |p 1| ≤ 8*T) (low : height p < T^2/100)
    {P Q : Space 3 →L[ℝ] ℝ}
    (ends : ∀ t ∈ ({-T,T} : Set ℝ), p+t • v ∈ contactSet Ω f P ∧
      p+t • v ∈ contactSet Ω u Q ∧ 0 ≤ height (p+t • v))
    (patch : ∀ t ∈ Icc (-(64*T)) (64*T), ∀ s ∈ Icc (-(64*T)) (64*T), gridPoint s t ∈ N) : False := by
  let e := swapHorizontal
  have first := low_wall_chord fc inc aff flat p v unit pos s0 s1
    (fun t h => ⟨(ends t h).1,(ends t h).2.2⟩) patch
  have rc : ConvexOn ℝ (e ⁻¹' Ω) (u ∘ e) := uc.comp_affineMap e.toLinearEquiv.toAffineMap
  obtain ⟨oa,ofl⟩ := swap_odd_rulings odd uflat
  let q := Q.comp e.toContinuousLinearMap
  have end' (t) (ht : t ∈ ({-T,T} : Set ℝ)) : e p+t • e v ∈ contactSet (e ⁻¹' Ω) (u ∘ e) q ∧
      0 ≤ height (e p+t • e v) := by
    rw [← map_smul,← map_add]
    have data := ends t ht
    exact ⟨swap_chart_contact data.2.1,(swap_height _).symm ▸ data.2.2⟩
  have opatch (s) (hs : s ∈ Icc (-(64*T)) (64*T)) (t) (ht : t ∈ Icc (-(64*T)) (64*T)) :
      gridPoint t s ∈ e ⁻¹' N := by
    change swapHorizontal (gridPoint t s) ∈ N
    rw [swap_gridPoint]
    exact patch t ht s hs
  have second := low_wall_chord rc (preimage_mono inc) oa ofl (e p) (e v) ((e.norm_map _).trans unit)
    pos s1 s0 end' opatch
  have x0 : |v 0| * T^2 ≤ height p := by simpa only [e,(swap_coord v).2.1,swap_height] using second.1
  have small (x : ℝ) (bound : |x| * T^2 ≤ height p) : |x| < 1/100 := by
    apply (lt_of_mul_lt_mul_right _ (sq_nonneg T) : |x| < 1/100)
    linarith only [bound,low]
  have v0 := small _ x0
  have v1 := small _ first.1
  have sl : |heightSlope p v| < 1/50 := by
    apply (lt_of_mul_lt_mul_right _ pos.le : |heightSlope p v| < 1/50)
    nlinarith only [first.2.1,low,mul_le_mul_of_nonneg_right cap pos.le]
  have bound {s x : ℝ} (hs : |s| ≤ 8*T) (hx : |x| < 1/100) : |s*x| ≤ 8/100 := by
    rw [abs_mul]
    exact (mul_le_mul (hs.trans (by linarith)) hx.le (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring)
  have v2 : |v 2| < 1/5 := by
    have eq : v 2=heightSlope p v+p 1*v 0+p 0*v 1 := by unfold heightSlope; ring
    linarith only [show |v 2| ≤ |heightSlope p v|+|p 1*v 0|+|p 0*v 1| by
      calc |v 2| = |heightSlope p v+p 1*v 0+p 0*v 1| := congrArg abs eq
           _ ≤ _ := (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _),
      sl,bound s1 v0,bound s0 v1]
  have norm := EuclideanSpace.real_norm_sq_eq v
  rw [unit,Fin.sum_univ_three] at norm
  have square {s k : ℝ} (h : |s| < k) : s^2 < k^2 := by simpa only [sq_abs] using
    (sq_lt_sq₀ (abs_nonneg s) ((abs_nonneg s).trans h.le)).mpr h
  linarith only [norm,square v0,square v1,square v2]

end AFEquality.Parabolic
