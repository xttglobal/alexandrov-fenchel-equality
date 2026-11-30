/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallPointContacts

/-! The ambient ball window used for the two wall cases. Strict confinement
of the clipped common contact confines the entire common contact. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Extrusion Extrusion.WallLeaf

def wallBallWindow {Ω : Set (Space 3)} (op : IsOpen Ω) (cv : Convex ℝ Ω)
    {R : ℝ} (pos : 0 < R) (inc : closedBall (0 : Space 3) R ⊆ Ω) : MixedChartWindow 3 where
  domain := Ω
  isOpen := op
  convex := cv
  region := closedBall 0 R
  compact := isCompact_closedBall _ _
  nonempty := ⟨0,mem_closedBall_self pos.le⟩
  subset := inc

theorem wallBallWindow_hit {Ω : Set (Space 3)} (op : IsOpen Ω) (cv : Convex ℝ Ω)
    {R : ℝ} (pos : 0 < R) (inc : closedBall (0 : Space 3) R ⊆ Ω)
    (x : Space 3) (u : Sphere 3) (inside : x ∈ ball 0 R) :
    (plane ⁻¹' (frameWindow (wallBallWindow op cv pos inc) (wallPointFrame x u)).region).Nonempty := by
  refine ⟨0,?_⟩
  change wallPointFrame x u (plane 0) ∈ closedBall 0 R
  simpa using ball_subset_closedBall inside

theorem wallBallWindow_interior {Ω : Set (Space 3)} (op : IsOpen Ω) (cv : Convex ℝ Ω)
    {R : ℝ} (pos : 0 < R) (inc : closedBall (0 : Space 3) R ⊆ Ω)
    (e : Space 3 ≃ᵃⁱ[ℝ] Space 3)
    (hit : (plane ⁻¹' (frameWindow (wallBallWindow op cv pos inc) e).region).Nonempty) :
    (fun z => e (plane z)) ⁻¹' ball 0 R ⊆
      interior (sectionWindow (frameWindow (wallBallWindow op cv pos inc) e) hit).region :=
  interior_maximal (preimage_mono ball_subset_closedBall)
    (isOpen_ball.preimage (e.continuous.comp plane_embedding.continuous))

/-- A contact beyond the ball would give a contact on the sphere, by the
intermediate value theorem on the convex contact set. -/
theorem wall_eq_clipped_of_confined {C : Set (Space 3)} (cv : Convex ℝ C)
    {x : Space 3} {R : ℝ} (start : x ∈ C) (inside : x ∈ ball 0 R)
    (confined : closedBall 0 R ∩ C ⊆ ball 0 R) : C = closedBall 0 R ∩ C := by
  apply Subset.antisymm _ inter_subset_right
  intro y hy
  refine ⟨?_,hy⟩
  by_contra out
  have far : R < ‖y‖ := lt_of_not_ge (fun h => out (mem_closedBall_zero_iff.mpr h))
  obtain ⟨z,hz,eq⟩ := cv.isPreconnected.intermediate_value start hy continuous_norm.continuousOn
    (show R ∈ Icc ‖x‖ ‖y‖ from ⟨(mem_ball_zero_iff.mp inside).le,far.le⟩)
  exact (mem_ball_zero_iff.mp (confined ⟨mem_closedBall_zero_iff.mpr eq.le,hz⟩)).ne eq

theorem full_wall_of_confined_clips {C₀ C₁ : Set (Space 3)} (c₀ : Convex ℝ C₀)
    (c₁ : Convex ℝ C₁) {x : Space 3} {R : ℝ} (start : x ∈ C₀ ∩ C₁)
    (inside : x ∈ ball 0 R)
    (confined : (closedBall 0 R ∩ C₀) ∩ (closedBall 0 R ∩ C₁) ⊆ ball 0 R) :
    C₀ ∩ C₁ = (closedBall 0 R ∩ C₀) ∩ (closedBall 0 R ∩ C₁) := by
  have regroup : closedBall 0 R ∩ (C₀ ∩ C₁) = (closedBall 0 R ∩ C₀) ∩ (closedBall 0 R ∩ C₁) := by
    ext; simp only [mem_inter_iff]; tauto
  exact (wall_eq_clipped_of_confined (c₀.inter c₁) start inside (regroup ▸ confined)).trans regroup

end AFEquality.Parabolic
