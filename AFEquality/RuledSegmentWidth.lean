/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapContacts

/-! The width estimate for ruled segments. Secants through the
one-eighth and seven-eighths rulings compare their nonnegative affine
traces in both directions. The only exception is a common affine patch. -/

noncomputable section
namespace AFEquality.Parabolic
open Set

private theorem near_ruling_secant (p : Space 3) {T : ℝ} (nonzero : T ≠ 0) :
    chord (1/7) p (gridPoint (p 0-height p/T) (p 1+7*T)) =
      gridPoint (p 0-height p/(7*T)) (p 1+T) := by
  ext j
  fin_cases j <;> simp [chord,gridPoint,height,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;>
    field_simp <;> ring

private theorem affine_row_bounds {a b L s : ℝ} (hL : 0 < L)
    (left : 0 ≤ a*(-L)+b) (right : 0 ≤ a*L+b) (inside : |s| < 3*L/4) :
    b/4 ≤ a*s+b ∧ a*s+b ≤ 7*b/4 ∧ (0 < b → b/4 < a*s+b) := by
  have bound : |a| * L ≤ b := by rw [← abs_of_pos hL,← abs_mul]; apply abs_le.mpr; constructor <;> linarith
  have hi := mul_le_mul_of_nonneg_left inside.le (abs_nonneg a)
  have ab := abs_le.mp (show |a*s| ≤ 3*b/4 by rw [abs_mul]; linarith)
  refine ⟨by linarith,by linarith,?_⟩
  intro pos
  by_cases z : a=0
  · rw [z,zero_mul,zero_add]; linarith
  have hi := mul_lt_mul_of_pos_left inside (abs_pos.mpr z)
  have ab := abs_lt.mp (show |a*s| < 3*b/4 by rw [abs_mul]; linarith)
  linarith

/-- Two points on a common zero contact, on opposite ends of an interval
of ruled data, force both interior rulings into the contact if their
transverse separation exceeds 32 times the height bound divided by L. -/
theorem wide_segment_flat_rulings {Ω : Set (Space 3)} {f : Space 3 → ℝ}
    (cv : ConvexOn ℝ Ω f) (nn : ∀ z ∈ Ω, 0 ≤ f z)
    {p q : Space 3} (pin : p ∈ Ω) (qin : q ∈ Ω) (zp : f p=0) (zq : f q=0)
    {L h : ℝ} (hL : 0 < L) (sp : |p 0| ≤ L/2) (sq : |q 0| ≤ L/2)
    (hp : |height p| ≤ h) (hq : |height q| ≤ h) (wide : 32*h < L*(q 1-p 1))
    (ruled : ∀ t ∈ Icc (p 1) (q 1), ∃ a b : ℝ, ∀ s ∈ Icc (-L) L,
      gridPoint s t ∈ Ω ∧ f (gridPoint s t)=a*s+b) :
    let T := (q 1-p 1)/8
    ∀ s ∈ Icc (-L) L, f (gridPoint s (p 1+T))=0 ∧ f (gridPoint s (q 1-T))=0 := by
  intro T
  have hn := (abs_nonneg _).trans hp
  have pos : 0 < T := by
    have order := pos_of_mul_pos_right (show 0 < L*(q 1-p 1) by linarith) hL.le
    dsimp only [T]; positivity
  have gap : q 1-p 1=8*T := by dsimp only [T]; ring
  let u := p 1+T
  let v := q 1-T
  obtain ⟨a,b,row₁⟩ := ruled u ⟨by dsimp [u]; linarith,by dsimp [u]; linarith⟩
  obtain ⟨c,d,row₂⟩ := ruled v ⟨by dsimp [v]; linarith,by dsimp [v]; linarith⟩
  have contracted {e : ℝ} (height : |e| ≤ h) : |e/T| < L/4 := by
    rw [abs_div,abs_of_pos pos,div_lt_iff₀ pos]
    nlinarith only [height,wide,congrArg (fun z : ℝ => L*z) gap]
  have small {x e : ℝ} (hx : |x| ≤ L/2) (he : |e| ≤ h) :
      |x-e/T| < 3*L/4 ∧ |x-e/(7*T)| < 3*L/4 := by
    have bound := contracted he
    have div : |e/(7*T)| ≤ |e/T| := by
      rw [show e/(7*T)=e/T/7 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<7)]
      linarith only [abs_nonneg (e/T)]
    exact ⟨(abs_sub _ _).trans_lt (by linarith),(abs_sub _ _).trans_lt (by linarith)⟩
  let A := p 0-height p/(7*T)
  let B := p 0-height p/T
  let C := q 0+height q/(7*T)
  let D := q 0+height q/T
  obtain ⟨hB,hA⟩ := small sp hp
  have hCD := small (e := -height q) sq (by rwa [abs_neg])
  simp only [neg_div,sub_neg_eq_add] at hCD
  have hC : |C| < 3*L/4 := hCD.2
  have hD : |D| < 3*L/4 := hCD.1
  have inside {s : ℝ} (hs : |s| < 3*L/4) : s ∈ Icc (-L) L := abs_le.mp (hs.le.trans (by linarith))
  have rowBounds {a b t : ℝ} (row : ∀ s ∈ Icc (-L) L, gridPoint s t ∈ Ω ∧ f (gridPoint s t)=a*s+b) :
      0 ≤ a*(-L)+b ∧ 0 ≤ a*L+b := by
    have end₁ := row (-L) ⟨le_rfl,by linarith⟩
    have end₂ := row L ⟨by linarith,le_rfl⟩
    exact ⟨end₁.2 ▸ nn _ end₁.1,end₂.2 ▸ nn _ end₂.1⟩
  obtain ⟨lb,rb⟩ := rowBounds row₁
  obtain ⟨ld,rd⟩ := rowBounds row₂
  have left : chord (1/7) p (gridPoint B v)=gridPoint A u := by
    simpa only [u,v,A,B,show q 1-T=p 1+7*T by linarith] using near_ruling_secant p pos.ne'
  have right : chord (1/7) q (gridPoint D u)=gridPoint C v := by
    simpa only [u,v,C,D,mul_neg,div_neg,sub_neg_eq_add,add_neg_cancel_right,← sub_eq_add_neg,
      show q 1-7*T=p 1+T by linarith] using near_ruling_secant q (neg_ne_zero.mpr pos.ne')
  have bound {w : Space 3} (wi : w ∈ Ω) (zero : f w=0) {y : Space 3} (yi : y ∈ Ω) :
      7*f (chord (1/7) w y) ≤ f y := by
    have v := cv.2 wi yi (by norm_num : 0 ≤ 1-(1/7:ℝ)) (by norm_num : 0 ≤ (1/7:ℝ)) (by norm_num)
    change f (chord (1/7) w y) ≤ (1-1/7)*f w+(1/7)*f y at v
    rw [zero] at v
    linarith
  have I := bound pin zp (row₂ B (inside hB)).1
  have J := bound qin zq (row₁ D (inside hD)).1
  rw [left,(row₁ A (inside hA)).2,(row₂ B (inside hB)).2] at I
  rw [right,(row₂ C (inside hC)).2,(row₁ D (inside hD)).2] at J
  have estA := affine_row_bounds hL lb rb hA
  have estB := affine_row_bounds hL ld rd hB
  have estC := affine_row_bounds hL ld rd hC
  have estD := affine_row_bounds hL lb rb hD
  change _ ≤ a*A+b ∧ _ at estA
  change _ ≤ c*B+d ∧ _ at estB
  have same : b=d := by apply le_antisymm <;> linarith only [I,J,estA.1,estB.2.1,estC.1,estD.2.1]
  have b0 : b=0 := by
    by_contra nonzero
    have positive : 0 < b := lt_of_le_of_ne (by linarith only [lb,rb]) (Ne.symm nonzero)
    have strict := estA.2.2 positive
    linarith only [strict,estB.2.1,I,same]
  have d0 : d=0 := same.symm.trans b0
  have slopes {a b : ℝ} (l : 0 ≤ a*(-L)+b) (r : 0 ≤ a*L+b) (z : b=0) : a=0 :=
    (mul_eq_zero.mp (show a*L=0 by linarith)).resolve_right hL.ne'
  intro s hs
  rw [(row₁ s hs).2,(row₂ s hs).2,slopes lb rb b0,slopes ld rd d0,b0,d0]
  simp

/-- The endpoint form of the double-ruling width bound. The heights at
the two endpoints may have different signs. -/
theorem double_contact_segment_width {Ω N : Set (Space 3)} {f : Space 3 → ℝ}
    (cv : ConvexOn ℝ Ω f) (inc : N ⊆ Ω) (aff : affineOnDoubleRulings N f)
    (flat : doubleRulingFlats N f) {p : Space 3 →L[ℝ] ℝ} {x y : Space 3}
    (xc : x ∈ contactSet Ω f p) (yc : y ∈ contactSet Ω f p) {L h : ℝ} (hL : 0 < L)
    (xs : |x 0| ≤ L/2) (ys : |y 0| ≤ L/2) (xh : |height x| ≤ h) (yh : |height y| ≤ h)
    (patch : ∀ t ∈ uIcc (x 1) (y 1), ∀ s ∈ Icc (-L) L, gridPoint s t ∈ N) :
    |y 1-x 1| ≤ 32*h/L := by
  wlog order : x 1 ≤ y 1 generalizing x y
  · rw [abs_sub_comm]
    apply this yc xc ys xs yh xh _ (le_of_not_ge order)
    rwa [uIcc_comm]
  rw [abs_of_nonneg (sub_nonneg.mpr order),le_div_iff₀ hL,mul_comm]
  by_contra! wide
  rw [uIcc_of_le order] at patch
  let v := f x-p x
  let g (z : Space 3) := f z-p z-v
  have gc : ConvexOn ℝ Ω g := ((cv.sub (p.toLinearMap.concaveOn cv.1)).add_const (-v)).congr
    (fun z _ => by change f z-p z + -v=f z-p z-v; ring)
  have nn (z) (hz : z ∈ Ω) : 0 ≤ g z := by
    have h := xc.2 z hz
    rw [map_sub] at h
    dsimp [g,v]; linarith
  have rows (t : ℝ) (ht : t ∈ Icc (x 1) (y 1)) : ∃ a b : ℝ, ∀ s ∈ Icc (-L) L,
      gridPoint s t ∈ Ω ∧ g (gridPoint s t)=a*s+b := by
    obtain ⟨a,b,line⟩ := aff t
    refine ⟨a-p (xyz 1 0 t),b-p (gridPoint 0 t)-v,fun s hs => ⟨inc (patch t ht s hs),?_⟩⟩
    have decompose : gridPoint s t=gridPoint 0 t+s • xyz 1 0 t := by
      ext j; fin_cases j <;> simp [gridPoint,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    dsimp only [g]
    rw [line s (patch t ht s hs),decompose,map_add,map_smul,smul_eq_mul]
    ring
  have z := wide_segment_flat_rulings gc nn xc.1 yc.1 (sub_self _) (sub_eq_zero.mpr (contact_intercept yc xc))
    hL xs ys xh yh wide rows 0 (by constructor <;> linarith)
  let T := (y 1-x 1)/8
  let a := x 1+T
  let b := y 1-T
  have pos : 0 < T := by
    have hn := (abs_nonneg _).trans xh
    have h := pos_of_mul_pos_right (show 0 < L*(y 1-x 1) by linarith) hL.le
    dsimp only [T]; positivity
  have sep : y 1-x 1=8*T := by dsimp [T]; ring
  have ab : a < b := by dsimp only [a,b]; linarith
  have aIn : a ∈ Icc (x 1) (y 1) := by dsimp only [a]; constructor <;> linarith
  have bIn : b ∈ Icc (x 1) (y 1) := by dsimp only [b]; constructor <;> linarith
  have inN (t) (ht : t ∈ Icc (x 1) (y 1)) := patch t ht 0 (by constructor <;> linarith)
  have contact (t) (ht : t ∈ Icc (x 1) (y 1)) (eq : g (gridPoint 0 t)=0) :
      gridPoint 0 t ∈ contactSet Ω f p := by
    refine ⟨inc (inN t ht),fun w hw => ?_⟩
    have h := xc.2 w hw
    dsimp only [g,v] at eq
    rw [map_sub] at h ⊢
    linarith
  have mid : chord (1/2) (gridPoint 0 a) (gridPoint 0 b)=gridPoint 0 ((a+b)/2) := by
    ext j; fin_cases j <;> simp [chord,gridPoint,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;> ring
  have mt : (a+b)/2 ∈ Icc (x 1) (y 1) := ⟨by linarith only [aIn.1,bIn.1],by linarith only [aIn.2,bIn.2]⟩
  have impossible := second_eq_at_graph_contact cv flat (contact a aIn z.1) (contact b bIn z.2)
    (s := (1/2:ℝ)) (by constructor <;> norm_num) (mid ▸ inN _ mt) (by rw [mid]; simp [height,gridPoint])
  exact ab.ne (by simpa [gridPoint] using impossible)

end AFEquality.Parabolic
