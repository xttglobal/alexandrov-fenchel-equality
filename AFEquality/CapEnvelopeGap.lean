/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.EnvelopeFlatContact
import AFEquality.EnvelopePositiveMass

/-! Separating the graph at a point without a symmetric affine segment
from all boundary values. This supplies a strict support perturbation in
the chart version of the cap comparison. -/

noncomputable section
namespace AFEquality
open Set Metric Parabolic

theorem envelope_gap_at_no_flat {n : ℕ} [NeZero n] {φ : Space n → ℝ} (hf : ConvexOn ℝ univ φ)
    {c x : Space n} {r : ℝ} (hr : 0 < r) (hx : x ∈ ball c r)
    (none : ∀ d ∈ symmetricFlatDirections φ x, d=0) :
    φ x < boundaryEnvelope (Metric.sphere c r) φ x := by
  let S := Metric.sphere c r
  have hull : convexHull ℝ S=closedBall c r := convexHull_sphere_eq_closedBall c hr.le
  have inside : x ∈ convexHull ℝ S := hull.symm ▸ ball_subset_closedBall hx
  have cont : ContinuousOn φ S := (hf.continuousOn isOpen_univ).mono (subset_univ _)
  have upper := le_boundaryEnvelope (isCompact_sphere c r) cont
    (hf.subset (subset_univ _) (convex_convexHull ℝ S)) (fun _ _ => le_rfl) inside
  apply lt_of_le_of_ne upper
  intro eq
  obtain ⟨p,hp⟩ := subgradOn_nonempty isOpen_univ hf (mem_univ x)
  have mem := mem_contact_hull_of_envelope_eq (isCompact_sphere c r) (subset_univ _) cont inside
    (show x ∈ contactSet univ φ p from ⟨mem_univ x,hp⟩) eq
  obtain ⟨ι,hι,v,w,hv,_,pos,sum,bar⟩ := eq_pos_convex_span_of_mem_convexHull mem
  have inS (i) : v i ∈ S ∩ contactSet univ φ p := hv (mem_range_self i)
  have ne : Nonempty ι := by
    by_contra! empty
    letI : IsEmpty ι := empty
    simp at sum
  obtain ⟨i⟩ := ne
  have dir := positive_contact_vertex_flat hf v (fun j => (inS j).2) w (fun j => (pos j).le) sum bar (pos i)
  have same := sub_eq_zero.mp (none _ dir)
  exact (show dist x c < r from hx).ne (same ▸ (show dist (v i) c=r from (inS i).1))

/-- Strict affine inequalities are obtained simultaneously at the base point
and all points of the boundary sphere. -/
theorem exists_affine_cap_separator {n : ℕ} [NeZero n] {φ : Space n → ℝ} (hf : ConvexOn ℝ univ φ)
    {c x : Space n} {r : ℝ} (hr : 0 < r) (hx : x ∈ ball c r)
    (none : ∀ d ∈ symmetricFlatDirections φ x, d=0) :
    ∃ p : Space n →L[ℝ] ℝ, ∃ b : ℝ, φ x < p x+b ∧ ∀ y ∈ Metric.sphere c r, p y+b < φ y := by
  let S := Metric.sphere c r
  let g := boundaryEnvelope S φ
  have hS : IsCompact S := isCompact_sphere c r
  have cont : ContinuousOn φ S := (hf.continuousOn isOpen_univ).mono (subset_univ _)
  have hull : convexHull ℝ S=closedBall c r := convexHull_sphere_eq_closedBall c hr.le
  have cv : ConvexOn ℝ (closedBall c r) g := hull ▸ convex_boundaryEnvelope hS cont
  have inside : x ∈ interior (closedBall c r) := by rwa [interior_closedBall c hr.ne']
  obtain ⟨p,hp⟩ := subgradOn_nonempty isOpen_interior (cv.subset interior_subset cv.1.interior) inside
  rw [subgradOn_interior_eq cv inside] at hp
  have gap : φ x < g x := envelope_gap_at_no_flat hf hr hx none
  refine ⟨p,(φ x+g x)/2-p x,by linarith,?_⟩
  intro y hy
  have low := hp y (sphere_subset_closedBall hy)
  have eq : g y=φ y := boundaryEnvelope_eq_on_boundary hS cont
    (hf.subset (subset_univ _) (convex_convexHull ℝ S)) hy
  rw [map_sub,eq] at low
  linarith

end AFEquality
