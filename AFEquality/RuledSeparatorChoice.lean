/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledSeparatorChoiceDistance
import AFEquality.RulingGapFacets

/-! The Lipschitz separator pair for the two entries of the double
ruling, and the fixed separator triple. -/

noncomputable section
namespace AFEquality.Parabolic
open Set MeasureTheory
variable {Ω N : Set (Space 3)} {f g u : Space 3 → ℝ} {J : Set ℝ} {W r : ℝ}

def NoFacetCrossing (Ω : Set (Space 3)) (f : Space 3 → ℝ) (r : ℝ) (i : Fin 3) (h : ℝ) : Prop :=
  ∀ p a, a ∈ parabolicBox r → a i = -h → ∀ b, b ∈ parabolicBox r → b i = h →
    a ∈ contactSet Ω f p → b ∈ contactSet Ω f p → False

private theorem NoFacetCrossing.disjoint {i : Fin 3} {h : ℝ} (H : NoFacetCrossing Ω f r i h)
    (box : parabolicBox r ⊆ Ω) : Disjoint (boxFacetSlopes Ω f r i (-h)) (boxFacetSlopes Ω f r i h) := by
  apply disjoint_left.mpr
  rintro p ⟨x,⟨xb,xh⟩,xp⟩ ⟨y,⟨yb,yh⟩,yp⟩
  exact H p x xb xh y yb yh ⟨box xb,xp⟩ ⟨box yb,yp⟩

abbrev AssignedSeparator (Ω : Set (Space 3)) (f : Space 3 → ℝ) (r : ℝ) (i : Fin 3) (h : ℝ) :=
  FacetSeparator (boxFacetSlopes Ω f r i (-h)) (boxFacetSlopes Ω f r i h)

/-- The separator at a kink of the lateral entry. The kink itself
takes every unit-interval value, while earlier and later rulings take
their respective facet values. -/
theorem exists_ruled_kink_separator (H : AffineRuledWindow Ω N f J W) (ho : IsOpen Ω)
    (hf : ConvexOn ℝ Ω f) (cv : Convex ℝ N) (inc : N ⊆ Ω) (flat : doubleRulingFlats N f)
    (cj : IsCompact J) (box : parabolicBox r ⊆ N) (hr : 0 < r) (small : 7*r < W)
    (no : NoFacetCrossing Ω f r 1 r) {t : ℝ} (tj : t ∈ J) (tm : t ∈ Icc (-(r/2)) (r/2))
    (kink : ¬ (ruledFiber Ω f t).Subsingleton) :
    ∃ ξ : AssignedSeparator Ω f r 1 r,
      (∀ s ∈ J, s<t → EqOn ξ.toFun 0 (ruledFiber Ω f s)) ∧
      (∀ s ∈ J, t<s → EqOn ξ.toFun 1 (ruledFiber Ω f s)) ∧ ξ.toFun '' ruledFiber Ω f t = Icc 0 1 :=
  (H.probes ho hf cv inc cj (by linarith)).separator_at_kink
    (H.facetWindow_of_doubleRulingFlats ho hf cv inc flat box hr small no) tj tm kink
    (convex_subgradOn Ω f (gridPoint 0 t)).isPreconnected

/-- On a compact window only finitely many ruling fibers can
contain two slopes separated by at least the prescribed positive distance. -/
theorem finite_wide_rulings (H : AffineRuledWindow Ω N f J W) (ho : IsOpen Ω)
    (hf : ConvexOn ℝ Ω f) (cv : Convex ℝ N) (inc : N ⊆ Ω) (cj : IsCompact J) (hw : 0 < W)
    {ε : ℝ} (he : 0 < ε) :
    {t ∈ J | ∃ p ∈ ruledFiber Ω f t, ∃ q ∈ ruledFiber Ω f t, ε ≤ dist p q}.Finite :=
  (H.probes ho hf cv inc cj hw).finite_wide_fibers he

/-- On the chart, a fiber meeting both separated facet images can occur
at only finitely many rulings. -/
theorem finite_two_facet_rulings (H : AffineRuledWindow Ω N f J W) (ho : IsOpen Ω)
    (hf : ConvexOn ℝ Ω f) (cv : Convex ℝ N) (inc : N ⊆ Ω) (cj : IsCompact J) (hw : 0 < W)
    (box : parabolicBox r ⊆ N) {i : Fin 3} {h : ℝ} (no : NoFacetCrossing Ω f r i h) :
    {t ∈ J | (ruledFiber Ω f t ∩ boxFacetSlopes Ω f r i (-h)).Nonempty ∧
      (ruledFiber Ω f t ∩ boxFacetSlopes Ω f r i h).Nonempty}.Finite := by
  apply (H.probes ho hf cv inc cj hw).finite_two_facet_kinks
  · exact (compact_boxFacetSlopes ho hf (box.trans inc) _ _).isClosed
  · exact (compact_boxFacetSlopes ho hf (box.trans inc) _ _).isClosed
  · exact no.disjoint (box.trans inc)

/-- The stronger alternative of the separator choice, on the subgradients.
A possible exceptional first fiber is absorbed by the second separator. -/
structure RuledSeparatorPair (Ω : Set (Space 3)) (f g : Space 3 → ℝ) (J : Set ℝ) (r : ℝ) where
  first : AssignedSeparator Ω f r 1 r
  second : AssignedSeparator Ω g r 2 (2*r^2)
  alternative : (∀ t ∈ J, (first.toFun '' ruledFiber Ω f t).Subsingleton) ∨
    ∃ t ∈ Icc (-(r/2)) (r/2), (∀ s ∈ J, s ≠ t → (first.toFun '' ruledFiber Ω f s).Subsingleton) ∧
      (second.toFun '' ruledFiber Ω g t).Subsingleton

theorem RuledSeparatorPair.flat (P : RuledSeparatorPair Ω f g J r) {t : ℝ} (tj : t ∈ J) :
    (P.first.toFun '' ruledFiber Ω f t).Subsingleton ∨ (P.second.toFun '' ruledFiber Ω g t).Subsingleton := by
  rcases P.alternative with all | ⟨s,_,others,point⟩
  · exact Or.inl (all t tj)
  · by_cases e : t = s
    · exact Or.inr (e ▸ point)
    · exact Or.inl (others t tj e)

theorem RuledSeparatorPair.singleton_at (P : RuledSeparatorPair Ω f g J r) (ho : IsOpen Ω)
    (hf : ConvexOn ℝ Ω f) (hg : ConvexOn ℝ Ω g) {t : ℝ} (tj : t ∈ J) (inside : gridPoint 0 t ∈ Ω) :
    (∃ c, P.first.toFun '' ruledFiber Ω f t = {c}) ∨ (∃ c, P.second.toFun '' ruledFiber Ω g t = {c}) := by
  rcases P.flat tj with h | h
  · exact Or.inl (exists_eq_singleton_iff_nonempty_subsingleton.mpr
      ⟨(subgradOn_nonempty ho hf inside).image _,h⟩)
  · exact Or.inr (exists_eq_singleton_iff_nonempty_subsingleton.mpr
      ⟨(subgradOn_nonempty ho hg inside).image _,h⟩)

/-- The countable exceptional rulings of the separator choice carry a null
set of triples, including every value of the remaining first entry. -/
theorem RuledSeparatorPair.null_countable_values (P : RuledSeparatorPair Ω f g J r) {T : Set ℝ}
    (ct : T.Countable) (tj : T ⊆ J) :
    volume (⋃ t ∈ T, Icc (0:ℝ) 1 ×ˢ ((P.first.toFun '' ruledFiber Ω f t) ×ˢ
      (P.second.toFun '' ruledFiber Ω g t))) = 0 := by
  apply (measure_biUnion_null_iff ct).mpr
  intro t ht
  have null : volume ((P.first.toFun '' ruledFiber Ω f t) ×ˢ
      (P.second.toFun '' ruledFiber Ω g t)) = 0 := by
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    rcases P.flat (tj ht) with h | h
    · rw [h.measure_zero volume,zero_mul]
    · rw [h.measure_zero volume,mul_zero]
  rw [Measure.volume_eq_prod,Measure.prod_prod,null,mul_zero]

/-- The separator choice for the double ruling (§5 of the paper). All compactness,
probe ordering, facet compatibility and the finite two-facet exception are derived
from the chart data. -/
theorem exists_ruled_separator_pair (F : AffineRuledWindow Ω N f J W) (G : AffineRuledWindow Ω N g J W)
    (ho : IsOpen Ω) (hf : ConvexOn ℝ Ω f) (hg : ConvexOn ℝ Ω g) (cv : Convex ℝ N) (inc : N ⊆ Ω)
    (flat : doubleRulingFlats N f) (cj : IsCompact J) (window : Icc (-(r/2)) (r/2) ⊆ J)
    (box : parabolicBox r ⊆ N) (hr : 0 < r) (small : 7*r < W)
    (noF : NoFacetCrossing Ω f r 1 r) (noG : NoFacetCrossing Ω g r 2 (2*r^2)) :
    Nonempty (RuledSeparatorPair Ω f g J r) := by
  have hw : 0 < W := by linarith
  obtain ⟨ξ,η,alt⟩ := exists_ruled_separator_alternative (F.probes ho hf cv inc cj hw)
    (F.facetWindow_of_doubleRulingFlats ho hf cv inc flat box hr small noF) (half_pos hr) window
    (fun t _ => (convex_subgradOn Ω f (gridPoint 0 t)).isPreconnected)
    (G.probes ho hg cv inc cj hw) (compact_boxFacetSlopes ho hg (box.trans inc) 2 (-(2*r^2)))
    (compact_boxFacetSlopes ho hg (box.trans inc) 2 (2*r^2)) (noG.disjoint (box.trans inc))
  exact ⟨⟨ξ,η,alt⟩⟩

/-- The fixed separator triple uses a single pair and the prescribed distance
quotient on the two first-coordinate facets for the remaining entry. -/
def fixedRuledSeparators (pair : Nonempty (RuledSeparatorPair Ω f g J r))
    (ho : IsOpen Ω) (hu : ConvexOn ℝ Ω u) (box : parabolicBox r ⊆ Ω) (hr : 0 < r)
    (noU : NoFacetCrossing Ω u r 0 r) : AssignedSeparator Ω u r 0 r × RuledSeparatorPair Ω f g J r := by
  have facet (s : ℝ) (h : |s| ≤ r) : (boxFacetSlopes Ω u r 0 s).Nonempty := by
    have xb : xyz s 0 0 ∈ parabolicBox r := by
      change |xyz s 0 0 0| ≤ r ∧ |xyz s 0 0 1| ≤ r ∧ |xyz s 0 0 2| ≤ 2*r^2
      simpa only [xyz_first,xyz_second,xyz_third,abs_zero] using
        And.intro h (And.intro hr.le (show 0≤2*r^2 by positivity))
    obtain ⟨p,hp⟩ := subgradOn_nonempty ho hu (box xb)
    exact ⟨p,xyz s 0 0,⟨xb,xyz_first ..⟩,hp⟩
  exact ⟨quotientFacetSeparator (compact_boxFacetSlopes ho hu box _ _).isClosed
    (compact_boxFacetSlopes ho hu box _ _) (facet (-r) (by simp [abs_of_pos hr]))
    (facet r (abs_of_pos hr).le) (noU.disjoint box),Classical.choice pair⟩

end AFEquality.Parabolic
