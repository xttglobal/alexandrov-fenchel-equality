/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapStripChords
import AFEquality.RulingGapStripLimit

/-! Identifying the limit quadric using the Hausdorff-convergent
chords, and controlling the height of the entire off-piece strip. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology

private theorem finite_chord_distance {R : ℝ} {a : Space 3} (inside : a ∈ ball (0 : Space 3) R)
    (v : Sphere 3) {t : ℝ} (anchor : gridPoint 0 t ∈ ball (0 : Space 3) R) :
    hausdorffEDist (ballLineChord R a v) (horizontalRulingChord R t) ≠ ⊤ := by
  apply hausdorffEDist_ne_top_of_nonempty_of_bounded
  · exact ⟨a,ball_subset_closedBall inside,0,by simp⟩
  · exact ⟨gridPoint 0 t,ball_subset_closedBall anchor,by simp [gridPoint],by simp [gridPoint]⟩
  · exact isBounded_closedBall.subset (fun _ h => h.1)
  · exact isBounded_closedBall.subset (fun _ h => h.1)

/-- The limiting equation vanishes on every point of every covered
ruling. Coverage concerns the second coordinate only. The test point
on a limiting chord is approximated by a point of the quadric. -/
theorem limit_quadric_vanishes_on_covered_rulings {R : ℝ} {I J : Set ℝ}
    {C : ℕ → Fin 10 → ℝ} {q : Fin 10 → ℝ} (cv : Tendsto C atTop (𝓝 q))
    (X : ℕ → ℝ → Space 3) (V : ℕ → ℝ → Sphere 3) (inside : ∀ n, ∀ t ∈ I, X n t ∈ ball (0 : Space 3) R)
    (onQuadric : ∀ n, ∀ t ∈ I, ∀ x ∈ ballLineChord R (X n t) (V n t), affineQuadratic (C n) x=0)
    (coverage : ∀ᶠ n in atTop, J ⊆ (fun t => X n t 1) '' I)
    (converge : ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ t ∈ I, hausdorffDist
      (ballLineChord R (X n t) (V n t)) (horizontalRulingChord R (X n t 1)) < ε) :
    ∀ s t : ℝ, t ∈ J → gridPoint s t ∈ ball (0 : Space 3) R → affineQuadratic q (gridPoint s t)=0 := by
  intro s t tj pointIn
  let x := gridPoint s t
  by_contra nz
  let U := {p : (Fin 10 → ℝ) × Space 3 | affineQuadratic p.1 p.2≠0}
  have cont : Continuous (fun p : (Fin 10 → ℝ) × Space 3 => affineQuadratic p.1 p.2) := by unfold affineQuadratic; fun_prop
  have op : IsOpen U := isOpen_ne.preimage cont
  obtain ⟨ε,pos,avoid⟩ := Metric.isOpen_iff.mp op (q,x) nz
  obtain ⟨n,cl,⟨cover,coeff⟩⟩ := ((converge ε pos).and (coverage.and (cv (ball_mem_nhds q pos)))).exists
  obtain ⟨u,ui,ut⟩ := cover tj
  change X n u 1=t at ut
  have close := cl u ui
  rw [ut] at close
  have hit : x ∈ horizontalRulingChord R t := ⟨ball_subset_closedBall pointIn,by simp [x,gridPoint],by simp [x,gridPoint]⟩
  have anchor : gridPoint 0 t ∈ ball (0 : Space 3) R := by simpa [gridPoint] using grid_center_mem_ball pointIn
  obtain ⟨y,yi,near⟩ := exists_dist_lt_of_hausdorffDist_lt' hit close (finite_chord_distance (inside _ _ ui) _ anchor)
  have sample : (C n,y) ∈ ball (q,x) ε := by
    apply mem_ball.mpr
    rw [Prod.dist_eq]
    exact max_lt (mem_ball.mp coeff) near
  exact avoid sample (onQuadric n _ ui _ yi)

/-- Part (d)(ii): uniform convergence of the closed chords forces every
point of the entire strip to have uniformly small absolute height. -/
theorem full_strip_height_tends_to_zero {R : ℝ} {I : Set ℝ} (X : ℕ → ℝ → Space 3) (V : ℕ → ℝ → Sphere 3)
    (inside : ∀ n, ∀ t ∈ I, X n t ∈ ball (0 : Space 3) R)
    (converge : ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ t ∈ I, hausdorffDist
      (ballLineChord R (X n t) (V n t)) (horizontalRulingChord R (X n t 1)) < ε) :
    ∀ θ : ℝ, 0<θ → ∀ᶠ n in atTop, ∀ t ∈ I, ∀ x ∈ ballLineChord R (X n t) (V n t), |height x|<θ := by
  intro θ pos
  have cont : Continuous height := by unfold height; fun_prop
  obtain ⟨ε,ep,keep⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : Space 3) R).uniformContinuousOn_of_continuous cont.continuousOn) θ pos
  filter_upwards [converge ε ep] with n close
  intro t tin x member
  have anchor := grid_center_mem_ball (inside n t tin)
  obtain ⟨y,yi,near⟩ := exists_dist_lt_of_hausdorffDist_lt member (close t tin)
    (finite_chord_distance (inside n t tin) _ anchor)
  have level : height y=0 := by unfold height; rw [yi.2.2,yi.2.1,sub_self]
  simpa only [level,Real.dist_eq,sub_zero] using keep x member.1 y yi.1 near

end AFEquality.Parabolic
