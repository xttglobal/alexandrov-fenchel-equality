/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapWidth
import AFEquality.RuledSeparatorChoiceGeometry

/-! Ruling fibers and lateral facets. The resulting facet window applies
directly to the separator chosen for the double ruling. -/

noncomputable section
namespace AFEquality.Parabolic
open Set
variable {Ω N : Set (Space 3)} {F : Space 3 → ℝ} {J : Set ℝ} {W r : ℝ}

theorem AffineRuledWindow.ruling_contact_narrow (H : AffineRuledWindow Ω N F J W)
    (hf : ConvexOn ℝ Ω F) (cv : Convex ℝ N) (inc : N ⊆ Ω) (flat : doubleRulingFlats N F)
    (hw : 0 < W) {t : ℝ} (tj : t ∈ J) {p : RuledSlope} (hp : p ∈ ruledFiber Ω F t)
    {y : Space 3} (hy : y ∈ contactSet Ω F p ∩ N) (hr : r < W) (hor : |y 0| ≤ r) :
    |y 1 - t| ≤ |height y| / (W-r) := by
  obtain ⟨left,right⟩ := H.contacts inc tj hp
  exact double_ruling_contact_narrow hf cv flat hr (fun _ h =>
    grid_segment_mem ((convex_contactSet hf p).inter cv) hw
      ⟨left,H.left _ tj⟩ ⟨right,H.right _ tj⟩ h) hy hor

/-- Distinct double rulings have disjoint subgradient sets. -/
theorem AffineRuledWindow.distinct_fibers (H : AffineRuledWindow Ω N F J W)
    (hf : ConvexOn ℝ Ω F) (cv : Convex ℝ N) (inc : N ⊆ Ω) (flat : doubleRulingFlats N F)
    (hw : 0 < W) {t u : ℝ} (tj : t ∈ J) (uj : u ∈ J) (diff : t ≠ u) :
    Disjoint (ruledFiber Ω F t) (ruledFiber Ω F u) := by
  apply disjoint_left.mpr
  intro p ht hu
  have center := H.center cv uj
  have bound := H.ruling_contact_narrow hf cv inc flat hw tj ht
    (y := gridPoint 0 u) ⟨⟨inc center,hu⟩,center⟩ hw (by simp [gridPoint])
  have eq : u-t = 0 := abs_nonpos_iff.mp (by simpa [gridPoint,height] using bound)
  exact diff (sub_eq_zero.mp eq).symm

/-- The distance between the ruling parameter and the
second coordinate of a facet contact is at most the stated quadratic error. -/
theorem AffineRuledWindow.lateral_facet_bound (H : AffineRuledWindow Ω N F J W)
    (hf : ConvexOn ℝ Ω F) (cv : Convex ℝ N) (inc : N ⊆ Ω) (flat : doubleRulingFlats N F)
    (box : parabolicBox r ⊆ N) (hr : 0 < r) (small : 7*r < W)
    {t h : ℝ} (tj : t ∈ J) {p : RuledSlope} (pt : p ∈ ruledFiber Ω F t)
    (facet : p ∈ boxFacetSlopes Ω F r 1 h) : |h-t| ≤ 3*r^2/(W-r) ∧ 3*r^2/(W-r) < r/2 := by
  obtain ⟨y,⟨yb,yh⟩,yp⟩ := facet
  have w : r < W := by linarith
  have n := H.ruling_contact_narrow hf cv inc flat (hr.trans w) tj pt
    ⟨⟨inc (box yb),yp⟩,box yb⟩ w yb.1
  rw [yh] at n
  exact ⟨n.trans (div_le_div_of_nonneg_right (abs_height_on_box yb) (sub_pos.mpr w).le),
    (div_lt_iff₀ (sub_pos.mpr w)).mpr (by nlinarith only [mul_lt_mul_of_pos_left small hr])⟩

/-- Geometry supplies all six hypotheses of the separator's facet window.
The primitive opposite-facet exclusion is exactly the relevant conclusion of 32.44. -/
theorem AffineRuledWindow.facetWindow_of_doubleRulingFlats (H : AffineRuledWindow Ω N F J W)
    (ho : IsOpen Ω) (hf : ConvexOn ℝ Ω F) (cv : Convex ℝ N) (inc : N ⊆ Ω)
    (flat : doubleRulingFlats N F) (box : parabolicBox r ⊆ N) (hr : 0 < r) (small : 7*r < W)
    (noCross : ∀ p a, a ∈ parabolicBox r → a 1 = -r → ∀ b, b ∈ parabolicBox r → b 1 = r →
      a ∈ contactSet Ω F p → b ∈ contactSet Ω F p → False) :
    RuledFacetWindow J (ruledFiber Ω F) (boxFacetSlopes Ω F r 1 (-r)) (boxFacetSlopes Ω F r 1 r) (r/2) := by
  refine ⟨compact_boxFacetSlopes ho hf (box.trans inc) _ _,compact_boxFacetSlopes ho hf (box.trans inc) _ _,?_,
    fun {_ _} tj uj ne => H.distinct_fibers hf cv inc flat (by linarith) tj uj ne,?_,?_⟩
  · apply disjoint_left.mpr
    rintro p ⟨a,⟨ab,ah⟩,ap⟩ ⟨b,⟨bb,bh⟩,bp⟩
    exact noCross p a ab ah b bb bh ⟨inc (box ab),ap⟩ ⟨inc (box bb),bp⟩
  · intro t tj h
    apply disjoint_left.mpr
    intro p pt pb
    obtain ⟨a,b⟩ := H.lateral_facet_bound hf cv inc flat box hr small tj pt pb
    linarith [le_abs_self (r-t)]
  · intro t tj h
    apply disjoint_left.mpr
    intro p pa pt
    obtain ⟨a,b⟩ := H.lateral_facet_bound hf cv inc flat box hr small tj pt pa
    linarith [neg_le_abs (-r-t)]

end AFEquality.Parabolic
