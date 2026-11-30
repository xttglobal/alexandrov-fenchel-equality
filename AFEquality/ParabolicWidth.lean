/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Geometry
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The segment and lateral width estimates. Coordinates are
numbered from zero. The parabolic height is the signed vertical height above z = xy. -/

noncomputable section

namespace AFEquality.Parabolic

open Set Filter
open scoped Topology

def height (x : Space 3) : ℝ := x 2 - x 0 * x 1

def chord (s : ℝ) (a b : Space 3) := (1-s) • a + s • b

theorem height_chord (s : ℝ) (a b : Space 3) :
    height (chord s a b) = (1-s)*height a + s*height b +
      s*(1-s)*(b 0-a 0)*(b 1-a 1) := by
  simp [height, chord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- If the whole segment stays above the quadric, its lateral increments obey a sharp bound. -/
theorem chord_bound (a b : Space 3) (hz : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ height (chord s a b)) :
    -(Real.sqrt (height a) + Real.sqrt (height b))^2 ≤ (b 0-a 0)*(b 1-a 1) := by
  have ha : 0 ≤ height a := by simpa [chord] using hz 0 (by simp)
  have hb : 0 ≤ height b := by simpa [chord] using hz 1 (by simp)
  let X := (b 0-a 0)*(b 1-a 1)
  have approx (e : ℝ) (he : 0 < e) :
      -(Real.sqrt (height a+e) + Real.sqrt (height b+e))^2 ≤ X := by
    let p := Real.sqrt (height a+e)
    let q := Real.sqrt (height b+e)
    have hp : 0 < p := Real.sqrt_pos.mpr (by linarith)
    have hq : 0 < q := Real.sqrt_pos.mpr (by linarith)
    have hd : 0 < p+q := by positivity
    have hs : p/(p+q) ∈ Icc (0:ℝ) 1 :=
      ⟨by positivity, (div_le_one hd).mpr (by linarith)⟩
    have h := hz _ hs
    rw [height_chord] at h
    have hm : 1-p/(p+q) = q/(p+q) := by field_simp; ring
    rw [hm] at h
    have heq : p^2 = height a + e := Real.sq_sqrt (by linarith)
    have heq' : q^2 = height b + e := Real.sq_sqrt (by linarith)
    change 0 ≤ q/(p+q)*height a + p/(p+q)*height b + p/(p+q)*(q/(p+q))*(b 0-a 0)*(b 1-a 1) at h
    rw [mul_assoc (p/(p+q)*(q/(p+q)))] at h
    change 0 ≤ _ + _ + _ * X at h
    field_simp [hd.ne'] at h
    apply le_of_mul_le_mul_left (a := p*q) _ (by positivity)
    dsimp only [p, q] at heq heq' ⊢
    change p*q * (-(p+q)^2) ≤ p*q*X
    nlinarith only [h, mul_nonneg (le_of_lt he) (sq_nonneg (p+q)),
      congrArg (fun t => q*(p+q)*t) heq, congrArg (fun t => p*(p+q)*t) heq']
  apply le_of_tendsto_of_tendsto (f := fun e : ℝ => -(Real.sqrt (height a+e) +
      Real.sqrt (height b+e))^2) (g := fun _ => X) (b := 𝓝[>] (0 : ℝ))
  · have hc : Continuous fun e : ℝ => -(Real.sqrt (height a+e) + Real.sqrt (height b+e))^2 := by
      fun_prop
    simpa using (hc.continuousAt (x := 0)).continuousWithinAt.tendsto
  · exact tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with e he
    exact approx e he

private theorem endpoint_bound {ρ s a b h D : ℝ}
    (hρ : ρ ∈ Icc 0 (1/4 : ℝ)) (hs : s ∈ Icc (1/2-ρ) (1/2+ρ))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (form : h = (1-s)*a + s*b + s*(1-s)*D)
    (hD : -(√a + √b)^2 ≤ D) :
    (1-s)*D ≤ 4*h + 8*√b*√h - b - (1-4*ρ)*b := by
  obtain ⟨hρ₀, hρ₁⟩ := hρ
  obtain ⟨hsl, hsu⟩ := hs
  have hs₀ : 0 < s := by linarith
  have hs₁ : 0 < 1-s := by linarith
  have sqA := Real.sq_sqrt ha
  have sqB := Real.sq_sqrt hb
  have sqH := Real.sq_sqrt hh
  have gap : (s*√b - (1-s)*√a)^2 ≤ h := by
    rw [form]
    calc
      _ = (1-s)*a + s*b + s*(1-s)*(-(√a + √b)^2) := by
        nth_rw 2 [← sqA]
        nth_rw 2 [← sqB]
        ring
      _ ≤ _ := by gcongr
  have rootGap : s*√b - (1-s)*√a ≤ √h :=
    (le_abs_self _).trans <| by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt gap
  have sqCost : (s*√b)^2 - 2*(s*√b)*√h ≤ ((1-s)*√a)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left rootGap (show 0 ≤ s*√b by positivity),
      sq_nonneg ((1-s)*√a - s*√b)]
  have cost : s/(1-s)*b - 2/(1-s)*√b*√h ≤ (1-s)/s*a := by
    apply le_of_mul_le_mul_left (a := s*(1-s)) _ (by positivity)
    simp only [mul_pow, sqA, sqB] at sqCost
    field_simp [hs₀.ne', hs₁.ne']
    nlinarith only [sqCost]
  have frac : 1-4*ρ ≤ s/(1-s) := by
    apply (le_div_iff₀ hs₁).mpr
    nlinarith [mul_nonneg (show 0 ≤ s - (1/2-ρ) by linarith) (show 0 ≤ 2-4*ρ by linarith),
      sq_nonneg ρ]
  have inv₁ : 2/(1-s) ≤ 8 := (div_le_iff₀ hs₁).mpr (by linarith)
  have inv₀ : h/s ≤ 4*h := (div_le_iff₀ hs₀).mpr (by
    nlinarith [mul_nonneg hh (show 0 ≤ 4*s-1 by linarith)])
  have eq : (1-s)*D = h/s - b - (1-s)/s*a := by
    rw [form]
    field_simp
    ring
  rw [eq]
  linarith only [inv₀, cost, mul_le_mul_of_nonneg_right frac hb,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right inv₁ (Real.sqrt_nonneg b))
      (Real.sqrt_nonneg h)]

/-- Lateral width estimate on the upper side of the quadric. -/
theorem lateral_width {Z : Set (Space 3)} (hZ : Convex ℝ Z)
    (above : ∀ z ∈ Z, 0 ≤ height z) {L ρ s t : ℝ} (hL : 0 < L)
    (hρ : ρ ∈ Icc 0 (1/4 : ℝ)) (hs : s ∈ Icc (1/2-ρ) (1/2+ρ))
    (ht : t ∈ Icc (1/2-ρ) (1/2+ρ)) {a b c d : Space 3}
    (ha : a ∈ Z) (hb : b ∈ Z) (hc : c ∈ Z) (hd : d ∈ Z)
    (ha₁ : a 1 = -L) (hc₁ : c 1 = -L) (hb₁ : b 1 = L) (hd₁ : d 1 = L) :
    let y := chord s a b
    let y' := chord t c d
    y' 0 - y 0 ≤ (4/L)*(ρ*√(height c * height b) +
      (√(height c)+√(height b))*(√(height y)+√(height y'))) +
        10*(height y+height y')/L := by
  dsimp only
  have chordNN {p q : Space 3} (hp : p ∈ Z) (hq : q ∈ Z) (r : ℝ) (hr : r ∈ Icc 0 1) :
      0 ≤ height (chord r p q) :=
    above _ (hZ hp hq (by linarith [hr.2] : 0 ≤ 1-r) hr.1 (by ring))
  have diff {p q : Space 3} (hp : p ∈ Z) (hq : q ∈ Z) (hp₁ : p 1 = -L) (hq₁ : q 1 = L) :
      -(√(height p)+√(height q))^2 ≤ (q 0-p 0)*(2*L) := by
    simpa only [hp₁, hq₁, sub_neg_eq_add, two_mul] using chord_bound p q (chordNN hp hq)
  have form {p q : Space 3} (hp₁ : p 1 = -L) (hq₁ : q 1 = L) (r : ℝ) :
      height (chord r p q) = (1-r)*height p + r*height q + r*(1-r)*((q 0-p 0)*(2*L)) := by
    rw [height_chord, hp₁, hq₁]
    ring
  have hy := chordNN ha hb s ⟨by linarith [hρ.2, hs.1], by linarith [hρ.2, hs.2]⟩
  have hy' := chordNN hc hd t ⟨by linarith [hρ.2, ht.1], by linarith [hρ.2, ht.2]⟩
  have e₁ := endpoint_bound hρ hs (above _ ha) (above _ hb) hy
    (form ha₁ hb₁ s) (diff ha hb ha₁ hb₁)
  have hrev : 1-t ∈ Icc (1/2-ρ) (1/2+ρ) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have e₂ := endpoint_bound (D := (d 0 - c 0) * (2*L)) hρ hrev (above _ hd) (above _ hc) hy'
    (by rw [form hc₁ hd₁ t]; ring)
    (by simpa only [add_comm (√(height d))] using diff hc hd hc₁ hd₁)
  have e₃ := diff hc hb hc₁ hb₁
  rw [Real.sqrt_mul (above _ hc)]
  apply le_of_mul_le_mul_left (a := 2*L) _ (by positivity)
  field_simp [hL.ne']
  have hx (r : ℝ) (p q : Space 3) : chord r p q 0 = (1-r)*p 0 + r*q 0 := rfl
  rw [hx, hx]
  have sqB := Real.sq_sqrt (above _ hb)
  have sqC := Real.sq_sqrt (above _ hc)
  have penal := mul_nonneg (show 0 ≤ 1-4*ρ by linarith [hρ.2]) (sq_nonneg (√(height c)-√(height b)))
  nlinarith only [e₁, e₂, e₃, hy, hy', penal, sqB, sqC,
    congrArg (fun z => ρ*z) sqB, congrArg (fun z => ρ*z) sqC,
    mul_nonneg (Real.sqrt_nonneg (height c)) (Real.sqrt_nonneg (height (chord s a b))),
    mul_nonneg (Real.sqrt_nonneg (height b)) (Real.sqrt_nonneg (height (chord t c d)))]

private def flip : Space 3 →ₗ[ℝ] Space 3 where
  toFun x := WithLp.toLp 2 (fun j => if j = 1 then x j else -x j)
  map_add' x y := by ext j; by_cases hj : j = 1 <;> simp [hj,add_comm]
  map_smul' s x := by ext j; by_cases hj : j = 1 <;> simp [hj]

private theorem height_flip (x : Space 3) : height (flip x) = -height x := by
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [height,flip,h21]
  ring

private theorem flip_chord (s : ℝ) (a b : Space 3) : chord s (flip a) (flip b) = flip (chord s a b) := by
  simp [chord]

/-- The lateral width estimate on the lower side of the quadric. -/
theorem lateral_width_below {Z : Set (Space 3)} (hZ : Convex ℝ Z)
    (below : ∀ z ∈ Z, height z ≤ 0) {L ρ s t : ℝ} (hL : 0 < L)
    (hρ : ρ ∈ Icc 0 (1/4 : ℝ)) (hs : s ∈ Icc (1/2-ρ) (1/2+ρ))
    (ht : t ∈ Icc (1/2-ρ) (1/2+ρ)) {a b c d : Space 3}
    (ha : a ∈ Z) (hb : b ∈ Z) (hc : c ∈ Z) (hd : d ∈ Z)
    (ha₁ : a 1 = -L) (hc₁ : c 1 = -L) (hb₁ : b 1 = L) (hd₁ : d 1 = L) :
    let y := chord s a b
    let y' := chord t c d
    y 0 - y' 0 ≤ (4/L)*(ρ*√(|height c| * |height b|) +
      (√|height c|+√|height b|)*(√|height y|+√|height y'|)) +
        10*(|height y|+|height y'|)/L := by
  have nn : ∀ x ∈ flip '' Z, 0 ≤ height x := by
    rintro _ ⟨x,hx,rfl⟩
    simpa [height_flip] using below x hx
  have chordMem {x y : Space 3} {p : ℝ} (hx : x ∈ Z) (hy : y ∈ Z)
      (hp : p ∈ Icc (1/2-ρ) (1/2+ρ)) : chord p x y ∈ Z :=
    hZ hx hy (by linarith [hp.2,hρ.2] : 0 ≤ 1-p) (by linarith [hp.1,hρ.2] : 0 ≤ p) (by ring)
  have upper := lateral_width (hZ.linear_image flip) nn hL hρ hs ht
    (mem_image_of_mem flip ha) (mem_image_of_mem flip hb) (mem_image_of_mem flip hc) (mem_image_of_mem flip hd)
    (by simpa [flip] using ha₁) (by simpa [flip] using hc₁)
    (by simpa [flip] using hb₁) (by simpa [flip] using hd₁)
  dsimp only at upper ⊢
  rw [abs_of_nonpos (below _ hc),abs_of_nonpos (below _ hb),
    abs_of_nonpos (below _ (chordMem ha hb hs)),abs_of_nonpos (below _ (chordMem hc hd ht))]
  simpa only [flip_chord,height_flip,show ∀ x : Space 3, flip x 0 = -x 0 from fun _ => rfl,
    neg_sub_neg] using upper

end AFEquality.Parabolic
