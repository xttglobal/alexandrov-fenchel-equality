/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ParabolicWidth

/-! Finite-scale form of the final width estimate in the envelope crossing theorem. -/

noncomputable section
namespace AFEquality.Parabolic
open Set

def parabolicBox (r : ℝ) : Set (Space 3) :=
  {x | |x 0| ≤ r ∧ |x 1| ≤ r ∧ |x 2| ≤ 2*r^2}

theorem abs_height_on_box {r : ℝ} {x : Space 3} (hx : x ∈ parabolicBox r) :
    |height x| ≤ 3*r^2 := by
  have hm := mul_le_mul hx.1 hx.2.1 (abs_nonneg (x 1)) ((abs_nonneg (x 0)).trans hx.1)
  have hh := abs_sub (x 2) (x 0*x 1)
  rw [abs_mul] at hh
  change |x 2 - x 0*x 1| ≤ _
  linarith [hx.2.2]

theorem no_vertical_crossing {Z : Set (Space 3)} {r : ℝ} (hr : 0 < r)
    (oneSide : (∀ x ∈ Z, 0 ≤ height x) ∨ (∀ x ∈ Z, height x ≤ 0))
    {x y : Space 3} (hx : x ∈ Z) (hy : y ∈ Z) (bx : x ∈ parabolicBox r) (by' : y ∈ parabolicBox r)
    (lower : x 2 = -(2*r^2)) (upper : y 2 = 2*r^2) : False := by
  have prod (z : Space 3) (hz : z ∈ parabolicBox r) : |z 0*z 1| ≤ r^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul hz.1 hz.2.1 (abs_nonneg _) hr.le
  rcases oneSide with h | h
  · have H := h x hx
    rw [height,lower] at H
    nlinarith [(abs_le.mp (prod x bx)).1,sq_pos_of_pos hr]
  · have H := h y hy
    rw [height,upper] at H
    nlinarith [(abs_le.mp (prod y by')).2,sq_pos_of_pos hr]

private theorem width_estimate_small {L r A B H J : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hrL : r ≤ L/128) (ha : 0 ≤ A) (hb : 0 ≤ B) (hA : A ≤ (L/64)^2)
    (hB : B ≤ (L/64)^2) (hH : H ≤ 3*r^2) (hJ : J ≤ 3*r^2) :
    4/L*(r/(2*L)*√(A*B)+(√A+√B)*(√H+√J))+10*(H+J)/L < 2*r := by
  have sA : √A ≤ L/64 := (Real.sqrt_le_sqrt hA).trans_eq (Real.sqrt_sq (by positivity))
  have sB : √B ≤ L/64 := (Real.sqrt_le_sqrt hB).trans_eq (Real.sqrt_sq (by positivity))
  have root {t : ℝ} (h : t ≤ 3*r^2) : √t ≤ 2*r := by
    have h' : t ≤ (2*r)^2 := by nlinarith [sq_nonneg r]
    exact (Real.sqrt_le_sqrt h').trans_eq (Real.sqrt_sq (by positivity))
  have prod : √(A*B) ≤ (L/64)^2 := by
    rw [Real.sqrt_mul ha,sq]
    exact mul_le_mul sA sB (Real.sqrt_nonneg _) (by positivity)
  have mixed : (√A+√B)*(√H+√J) ≤ (2*(L/64))*(4*r) := by
    apply mul_le_mul (by linarith) (by linarith [root hH,root hJ]) (by positivity) (by positivity)
  have first := mul_le_mul_of_nonneg_left prod (by positivity : 0 ≤ r/(2*L))
  have bound := mul_le_mul_of_nonneg_left (add_le_add first mixed) (by positivity : 0 ≤ 4/L)
  have last := mul_le_mul_of_nonneg_left (add_le_add hH hJ) (by norm_num : (0:ℝ) ≤ 10)
  have last' := div_le_div_of_nonneg_right last hL.le
  apply (add_le_add bound last').trans_lt
  have err : 60*r^2/L ≤ 60*r/128 := (div_le_iff₀ hL).mpr
    (by nlinarith [mul_le_mul_of_nonneg_left hrL hr.le])
  calc
    _ = r/2048+r/2+60*r^2/L := by field_simp [ne_of_gt hL]; ring
    _ < 2*r := by linarith

/-- Two chords in a convex contact set on one side of the quadric cannot connect
opposite small-box faces once their four cross-sections have small enough height.
The cross-sections here are at second coordinates `±L`. -/
theorem no_lateral_crossing_of_sections {Z : Set (Space 3)} (hZ : Convex ℝ Z)
    (side : (∀ z ∈ Z, 0 ≤ height z) ∨ (∀ z ∈ Z, height z ≤ 0))
    {L r s t : ℝ} (hL : 0 < L) (hr : 0 < r) (hrL : r ≤ L/128)
    (hs : s ∈ Icc (1/2-r/(2*L)) (1/2+r/(2*L)))
    (ht : t ∈ Icc (1/2-r/(2*L)) (1/2+r/(2*L))) {a b c d : Space 3}
    (ha : a ∈ Z) (hb : b ∈ Z) (hc : c ∈ Z) (hd : d ∈ Z)
    (ha₁ : a 1 = -L) (hc₁ : c 1 = -L) (hb₁ : b 1 = L) (hd₁ : d 1 = L)
    (endA : |height a| ≤ (L/64)^2) (endB : |height b| ≤ (L/64)^2)
    (endC : |height c| ≤ (L/64)^2) (endD : |height d| ≤ (L/64)^2)
    (left : chord s a b ∈ parabolicBox r) (right : chord t c d ∈ parabolicBox r)
    (hl : chord s a b 0 = -r) (hh : chord t c d 0 = r) : False := by
  have hρ : r/(2*L) ∈ Icc 0 (1/4 : ℝ) :=
    ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  have boxL := abs_height_on_box left
  have boxR := abs_height_on_box right
  rcases side with above | below
  · have bound := lateral_width hZ above hL hρ hs ht ha hb hc hd ha₁ hc₁ hb₁ hd₁
    have small := width_estimate_small hL hr hrL (above _ hc) (above _ hb)
      ((le_abs_self _).trans endC) ((le_abs_self _).trans endB)
      ((le_abs_self _).trans boxL) ((le_abs_self _).trans boxR)
    dsimp only at bound
    rw [hh,hl] at bound
    linarith only [bound,small]
  · have bound := lateral_width_below hZ below hL hρ ht hs hc hd ha hb hc₁ ha₁ hd₁ hb₁
    have small := width_estimate_small hL hr hrL (abs_nonneg _) (abs_nonneg _) endA endD boxR boxL
    dsimp only at bound
    rw [hh,hl] at bound
    linarith only [bound,small]

end AFEquality.Parabolic
