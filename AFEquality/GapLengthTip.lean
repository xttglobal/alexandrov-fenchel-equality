/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthGeometry

/-! The far-edge twist of a page from the source plane and line
incidences: the incidence description of the extreme set, plane
variation, and the common plane at the gap ends. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module
open scoped Topology

/-- The direction condition for membership of a whole partner line in
the page plane follows by determining its intercept at one point. -/
theorem partner_line_in_page_plane {L : GapPartnerLine} {p : Space 3} {u : ℝ}
    (onLine : L.heightAt (p 1) = p 2) (onPlane : p 2 = u*p 1)
    (parallel : L.heightSlope = u) :
    ∀ x, (L.point x) 2 = u * (L.point x) 1 := by
  intro x
  simp only [GapPartnerLine.point,xyz_third,xyz_second]
  unfold GapPartnerLine.heightAt at onLine ⊢
  rw [parallel] at onLine ⊢
  nlinarith

/-- Apply plane variation (the plane is not locally constant) along the
far edge, using the common plane of the two gap ends. A line whose slope
agreed with that plane would be contained in it, as would the whole
plane spanned by the two rulings. Both planes have dimension two. -/
theorem far_edge_twist_of_plane_variation {E : Set (Space 3)} {q : Space 3} {u : ℝ}
    (B : Space 3 → GapPartnerLine) (A : Space 3 → Set (Space 3))
    (planes : Space 3 → AffineSubspace ℝ (Space 3))
    (page : ∀ p, p ∈ planes q ↔ p 2 = u*p 1)
    (span : ∀ p ∈ E, planes p = affineSpan ℝ (A p ∪ range (B p).point))
    (dim : ∀ p ∈ E, finrank ℝ (planes p).direction = 2)
    (through : ∀ p ∈ E, p ∈ A p ∧ (B p).heightAt (p 1) = p 2)
    (qe : q ∈ E) (sameLine : ∀ p ∈ E ∩ A q, A p = A q)
    (twist : q ∈ closure {p | p ∈ E ∩ A q ∧ planes p ≠ planes q}) :
    q ∈ closure {p | p ∈ E ∧ p 2 = u*p 1 ∧ (B p).heightSlope ≠ u} := by
  have axis : A q ⊆ planes q := by
    rw [span q qe]
    exact fun p h => subset_affineSpan ℝ _ (Or.inl h)
  apply closure_mono _ twist
  rintro p ⟨hp,ne⟩
  have plane := (page p).mp (axis hp.2)
  refine ⟨hp.1,plane,?_⟩
  intro parallel
  have inc : planes p ≤ planes q := by
    rw [span p hp.1,affineSpan_le]
    apply union_subset
    · rwa [sameLine p hp]
    · rintro _ ⟨x,rfl⟩
      exact (page _).mpr (partner_line_in_page_plane (through p hp.1).2 plane parallel x)
  have dimEq := Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le inc)
    ((dim p hp.1).trans (dim q qe).symm)
  have nonempty : (planes p : Set (Space 3)).Nonempty := by
    rw [span p hp.1]
    exact ⟨p,subset_affineSpan ℝ _ (Or.inl (through p hp.1).1)⟩
  exact ne (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le dimEq nonempty inc)

/-- An extreme start with the short-return property and relatively
closed line trace has a far extreme endpoint. Here x is the positive
transverse coordinate on its line, which may be rescaled relative to
arclength. -/
theorem gap_partner_far_end {E : Set (Space 3)} {B : Space 3 → GapPartnerLine} {s ℓ : ℝ}
    (starts : s ∈ gapPageStarts E B)
    (closed : IsClosed (Icc 0 ℓ ∩ (B (xyz s 0 0)).point ⁻¹' E))
    (returns : ∃ y ∈ Ioo 0 ℓ, (B (xyz s 0 0)).point y ∈ E) :
    ∃ y ∈ Ioo 0 ℓ, (B (xyz s 0 0)).point y ∈ E ∧
      ∀ w ∈ Ioo 0 y, (B (xyz s 0 0)).point w ∉ E := by
  obtain ⟨ε,pos,germ⟩ := starts
  obtain ⟨w,inside,mem⟩ := returns
  obtain ⟨k,hk,range,_,gap⟩ := first_extreme_after_initial_gap
    (T := (B (xyz s 0 0)).point ⁻¹' E) pos (disjoint_left.mpr fun {a} => germ a)
    closed ⟨w,inside,mem⟩
  exact ⟨k,range,hk,fun _ h => disjoint_left.mp gap h⟩

end AFEquality.Parabolic
