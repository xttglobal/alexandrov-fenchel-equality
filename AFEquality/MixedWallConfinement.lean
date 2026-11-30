/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledSegmentWidth
import AFEquality.EnvelopeBoxAssignment
import AFEquality.ContactHugging

/-! Transverse widths of the two slope contacts and confinement of
their entire intersection. The latter uses convexity to stop a segment at its
first encounter with the boundary of the window. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric

/-- The contact width bound for the double entry, applied directly to
the two endpoints. Only the patch of double rulings over the box is
needed. -/
theorem double_box_contact_width {Ω N : Set (Space 3)} {f : Space 3 → ℝ}
    (cv : ConvexOn ℝ Ω f) (inc : N ⊆ Ω) (aff : affineOnDoubleRulings N f)
    (flat : doubleRulingFlats N f) {L R : ℝ} (hL : 0 < L) (scale : R ≤ L/2)
    (patch : ∀ t ∈ Icc (-R) R, ∀ s ∈ Icc (-L) L, gridPoint s t ∈ N)
    {p : Space 3 →L[ℝ] ℝ} {x y : Space 3} (xc : x ∈ contactSet Ω f p)
    (yc : y ∈ contactSet Ω f p) (xb : x ∈ parabolicBox R) (yb : y ∈ parabolicBox R) :
    |y 1 - x 1| ≤ 96*R^2/L := by
  have bound := double_contact_segment_width cv inc aff flat xc yc hL (xb.1.trans scale)
    (yb.1.trans scale) (abs_height_on_box xb) (abs_height_on_box yb)
    (fun t ht => patch t (uIcc_subset_Icc (abs_le.mp xb.2.1) (abs_le.mp yb.2.1) ht))
  convert bound using 1 <;> ring

private theorem swap_contact {Ω : Set (Space 3)} {u : Space 3 → ℝ}
    {p : Space 3 →L[ℝ] ℝ} {x : Space 3} (xc : x ∈ contactSet Ω u p) :
    swapHorizontal x ∈ contactSet (swapHorizontal ⁻¹' Ω) (u ∘ swapHorizontal)
      (p.comp swapHorizontal.toContinuousLinearMap) := by
  refine ⟨by change swapHorizontal (swapHorizontal x) ∈ Ω; rw [swap_twice]; exact xc.1,?_⟩
  intro z hz
  change u (swapHorizontal (swapHorizontal x))+p (swapHorizontal (z-swapHorizontal x)) ≤ u (swapHorizontal z)
  rw [map_sub,swap_twice]
  exact xc.2 _ hz

/-- The contact width bound for the odd entry. In the exchanged ruling chart
the hypotheses on its chords and the germs along the quadric have the
double-entry form. -/
theorem odd_box_contact_width {Ω N : Set (Space 3)} {u : Space 3 → ℝ}
    (cv : ConvexOn ℝ Ω u) (inc : N ⊆ Ω)
    (aff : affineOnDoubleRulings (swapHorizontal ⁻¹' N) (u ∘ swapHorizontal))
    (flat : doubleRulingFlats (swapHorizontal ⁻¹' N) (u ∘ swapHorizontal))
    {L R : ℝ} (hL : 0 < L) (scale : R ≤ L/2)
    (patch : ∀ t ∈ Icc (-R) R, ∀ s ∈ Icc (-L) L, swapHorizontal (gridPoint s t) ∈ N)
    {p : Space 3 →L[ℝ] ℝ} {x y : Space 3} (xc : x ∈ contactSet Ω u p)
    (yc : y ∈ contactSet Ω u p) (xb : x ∈ parabolicBox R) (yb : y ∈ parabolicBox R) :
    |y 0 - x 0| ≤ 96*R^2/L := by
  have swapBox {z : Space 3} (h : z ∈ parabolicBox R) : swapHorizontal z ∈ parabolicBox R :=
    ⟨h.2.1,h.1,h.2.2⟩
  exact double_box_contact_width (cv.comp_linearMap swapHorizontal.toLinearEquiv.toLinearMap)
    (preimage_mono inc) aff flat hL scale patch (swap_contact xc) (swap_contact yc) (swapBox xb) (swapBox yb)

/-- If the contact is confined to a strip in each of two transverse
directions inside a square, convexity prevents it leaving the square. -/
theorem confine_in_graph_window {C : Set (Space 3)} (cv : Convex ℝ C)
    {x : Space 3} (xc : x ∈ C) {a b ρ ε : ℝ} (pos : 0 < ρ) (thin : ε < ρ)
    (graph : ∀ y ∈ C, y 2-x 2 = a*(y 0-x 0)+b*(y 1-x 1))
    (localWidth : ∀ y ∈ C, |y 0-x 0| ≤ ρ → |y 1-x 1| ≤ ρ →
      |y 0-x 0| ≤ ε ∧ |y 1-x 1| ≤ ε) :
    ∀ y ∈ C, |y 0-x 0| ≤ ε ∧ |y 1-x 1| ≤ ε ∧ |y 2-x 2| ≤ (|a|+|b|)*ε := by
  intro y yc
  let d := max |y 0-x 0| |y 1-x 1|
  have left : |y 0-x 0| ≤ d := le_max_left ..
  have right : |y 1-x 1| ≤ d := le_max_right ..
  have small : d ≤ ρ := by
    by_contra! far
    have hd := pos.trans far
    let t := ρ/d
    have tp : 0 < t := div_pos pos hd
    have tl : t ≤ 1 := (div_le_one hd).mpr far.le
    let z := chord t x y
    have zc : z ∈ C := cv xc yc (sub_nonneg.mpr tl) tp.le (by ring)
    have component (i : Fin 3) : |z i-x i| = t*|y i-x i| := by
      change |(1-t)*x i+t*y i-x i|=_
      rw [show (1-t)*x i+t*y i-x i=t*(y i-x i) by ring,abs_mul,abs_of_pos tp]
    have touch : max |z 0-x 0| |z 1-x 1|=ρ := by
      rw [component,component,← mul_max_of_nonneg _ _ tp.le]
      exact div_mul_cancel₀ ρ hd.ne'
    have zw := localWidth z zc ((le_max_left ..).trans_eq touch) ((le_max_right ..).trans_eq touch)
    exact thin.not_ge (touch ▸ max_le zw.1 zw.2)
  obtain ⟨lo,hi⟩ := localWidth y yc (left.trans small) (right.trans small)
  refine ⟨lo,hi,?_⟩
  rw [graph y yc,add_mul]
  exact (abs_add_le ..).trans (by rw [abs_mul,abs_mul]; gcongr)

/-- The window scale is positive even for a horizontal wall. -/
def mixedWallRadius (r a b : ℝ) := if |a|+|b|=0 then r else min r (30*r^2/(|a|+|b|))

theorem mixedWallRadius_bounds {r a b L : ℝ} (hr : 0 < r) (hL : 0 < L)
    (scale : r ≤ L/614400) (slope : |a|+|b| ≤ L/20480) :
    let ρ := mixedWallRadius r a b
    0 < ρ ∧ ρ ≤ r ∧ (|a|+|b|)*ρ ≤ 30*r^2 ∧ 400*(96*(4*r)^2/L) ≤ ρ := by
  let s := |a|+|b|
  have sp : 0 ≤ s := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have small : 400*(96*(4*r)^2/L) ≤ r := by
    rw [mul_div_assoc',div_le_iff₀ hL]
    nlinarith only [mul_le_mul_of_nonneg_left scale hr.le]
  unfold mixedWallRadius
  split_ifs with h
  · exact ⟨hr,le_rfl,by rw [h,zero_mul]; positivity,small⟩
  have positive : 0 < s := lt_of_le_of_ne sp (Ne.symm h)
  have small' : 400*(96*(4*r)^2/L) ≤ 30*r^2/s := by
    rw [le_div_iff₀ positive,mul_div_assoc',div_mul_eq_mul_div,div_le_iff₀ hL]
    nlinarith only [mul_le_mul_of_nonneg_left slope (sq_nonneg r)]
  refine ⟨lt_min hr (div_pos (by positivity) positive),min_le_left ..,?_,le_min small small'⟩
  exact (mul_le_mul_of_nonneg_left (min_le_right ..) sp).trans_eq (by change s*(30*r^2/s)=30*r^2; exact mul_div_cancel₀ _ positive.ne')

/-- The full common slope contact lies inside the smaller rectangle.
This works before intersecting with the closed envelope ball. -/
theorem mixed_contact_confined {Ω N : Set (Space 3)} {u f : Space 3 → ℝ}
    (cu : ConvexOn ℝ Ω u) (cf : ConvexOn ℝ Ω f) (inc : N ⊆ Ω)
    (fa : affineOnDoubleRulings N f) (ff : doubleRulingFlats N f)
    (ua : affineOnDoubleRulings (swapHorizontal ⁻¹' N) (u ∘ swapHorizontal))
    (uf : doubleRulingFlats (swapHorizontal ⁻¹' N) (u ∘ swapHorizontal))
    {L r a b : ℝ} (hr : 0 < r) (hL : 0 < L) (scale : r ≤ L/614400)
    (slope : |a|+|b| ≤ L/20480)
    (patch : ∀ t ∈ Icc (-(4*r)) (4*r), ∀ s ∈ Icc (-L) L,
      gridPoint s t ∈ N ∧ swapHorizontal (gridPoint s t) ∈ N)
    {p q : Space 3 →L[ℝ] ℝ} {x : Space 3} (xb : x ∈ parabolicBox r)
    (xu : x ∈ contactSet Ω u p) (xf : x ∈ contactSet Ω f q)
    (graph : ∀ y ∈ contactSet Ω u p ∩ contactSet Ω f q,
      y 2-x 2=a*(y 0-x 0)+b*(y 1-x 1)) :
    let ε := 96*(4*r)^2/L
    ∀ y ∈ contactSet Ω u p ∩ contactSet Ω f q,
      |y 0-x 0| ≤ ε ∧ |y 1-x 1| ≤ ε ∧ |y 2-x 2| ≤ (|a|+|b|)*ε := by
  intro ε
  let ρ := mixedWallRadius r a b
  obtain ⟨pos,small,vert,ratio⟩ := mixedWallRadius_bounds hr hL scale slope
  have en : 0 < ε := by dsimp [ε]; positivity
  refine confine_in_graph_window ((convex_contactSet cu p).inter (convex_contactSet cf q))
    ⟨xu,xf⟩ (ρ := ρ) pos (by change 400*ε ≤ ρ at ratio; linarith) graph ?_
  intro y yc s t
  have xb' : x ∈ parabolicBox (4*r) := ⟨by linarith [xb.1],by linarith [xb.2.1],by nlinarith [xb.2.2,sq_nonneg r]⟩
  have shift (i : Fin 3) : |y i| ≤ |y i-x i|+|x i| := by
    simpa only [sub_add_cancel] using abs_add_le (y i-x i) (x i)
  have zbd : |y 2-x 2| ≤ (|a|+|b|)*ρ := by
    rw [graph y yc,add_mul]
    exact (abs_add_le ..).trans (by rw [abs_mul,abs_mul]; gcongr)
  have yb : y ∈ parabolicBox (4*r) := ⟨by linarith [shift 0,xb.1],by linarith [shift 1,xb.2.1],
    by nlinarith only [shift 2,zbd.trans vert,xb.2.2]⟩
  exact ⟨odd_box_contact_width cu inc ua uf hL (by linarith) (fun t ht s hs => (patch t ht s hs).2)
      xu yc.1 xb' yb,
    double_box_contact_width cf inc fa ff hL (by linarith) (fun t ht s hs => (patch t ht s hs).1)
      xf yc.2 xb' yb⟩

end AFEquality.Parabolic
