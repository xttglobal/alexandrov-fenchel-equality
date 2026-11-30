/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CompactChartChange
import AFEquality.ChartIntegration

/-! A compactly supported difference of two finite global convex functions can be realized in a gnomonic chart, with identical spherical supports on the complementary hemisphere. -/

noncomputable section
namespace AFEquality.Extrusion
open Set Metric MeasureTheory
open scoped RealInnerProductSpace
variable {n : ℕ}

private theorem masked_chart_pairs (i : Fin (n+1)) (K P : Body (n+1)) {r R : ℝ} (hr : 0 < r) (lt : r < R) :
    ∃ T U : Body (n+1), EqOn (chartFunction i T) (chartFunction i K) (ball 0 r) ∧
      EqOn (chartFunction i U) (chartFunction i P) (ball 0 r) ∧
      EqOn (sphereSupport T) (sphereSupport U) (gnomonic i '' ball 0 R)ᶜ ∧
      ∀ x, chartFunction i K x = chartFunction i P x → chartFunction i T x = chartFunction i U x := by
  let u := gnomonic i 0
  obtain ⟨B,_,inner,outer⟩ := mask_caps K P u (capThreshold_pos R) (capThreshold_strictAnti hr.le lt)
  have on (x : Space n) (hx : x ∈ ball 0 r) := inner (gnomonic i x) (by
    have near := mem_image_of_mem (gnomonic i) hx
    rw [gnomonic_ball_cap i hr] at near
    exact near.le)
  refine ⟨hullPair K B,hullPair P B,?_,?_,?_,?_⟩
  · intro x hx
    have h := (on x hx).1
    rw [sphereSupport_gnomonic,sphereSupport_gnomonic] at h
    exact mul_left_cancel₀ (chartVector_inv_pos i x).ne' h
  · intro x hx
    have h := (on x hx).2
    rw [sphereSupport_gnomonic,sphereSupport_gnomonic] at h
    exact mul_left_cancel₀ (chartVector_inv_pos i x).ne' h
  · intro w outside
    have h : ¬capThreshold R < ⟪w.val,u.val⟫ := by
      intro near
      apply outside
      rw [gnomonic_ball_cap i (hr.trans lt)]
      exact near
    exact (outer w (le_of_not_gt h)).1.trans (outer w (le_of_not_gt h)).2.symm
  · intro x e
    change h (hullPair K B) _ = h (hullPair P B) _
    rw [h_hullPair,h_hullPair]
    exact congrArg (fun z => max z _) e

/-- A compact chart difference agrees on the entire Euclidean chart and vanishes on its complementary hemisphere. -/
theorem compact_difference_chart_realization (i : Fin (n+1)) (f g : Space n → ℝ)
    (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ univ g) (hc : HasCompactSupport (f-g)) :
    ∃ P Q : Body (n+1), (∀ x, chartFunction i P x-chartFunction i Q x = f x-g x) ∧
      EqOn (sphereSupport P) (sphereSupport Q) (range (gnomonic i))ᶜ := by
  obtain ⟨r,hr,cover⟩ := hc.isBounded.subset_ball_lt 0 (0:Space n)
  let R := r+1
  have lt : r < R := by dsimp [R]; linarith
  have pos : 0 < R := hr.trans lt
  have ne : (closedBall (0 : Space n) R).Nonempty := ⟨0,mem_closedBall_self pos.le⟩
  obtain ⟨K,_,k⟩ := exists_body_chart_eqOn i isOpen_univ (isCompact_closedBall 0 R) (subset_univ _) hf ne
  obtain ⟨L,_,l⟩ := exists_body_chart_eqOn i isOpen_univ (isCompact_closedBall 0 R) (subset_univ _) hg ne
  obtain ⟨P,Q,p,q,out,same⟩ := masked_chart_pairs i K L hr lt
  refine ⟨P,Q,?_,out.mono (compl_subset_compl.mpr (image_subset_range ..))⟩
  intro x
  by_cases inside : x ∈ ball 0 r
  · have incl := ball_subset_closedBall (ball_subset_ball lt.le inside)
    rw [p inside,q inside,k incl,l incl]
  have off : x ∉ tsupport (f-g) := fun h => inside (cover h)
  have zero : f x-g x=0 := (show (f-g) x=0 from image_eq_zero_of_notMem_tsupport off)
  rw [zero,sub_eq_zero]
  by_cases between : x ∈ ball 0 R
  · apply same
    rw [k (ball_subset_closedBall between),l (ball_subset_closedBall between)]
    exact sub_eq_zero.mp zero
  · have outside : gnomonic i x ∉ gnomonic i '' ball 0 R := by
      rintro ⟨y,hy,e⟩
      exact between ((Function.LeftInverse.injective (chartInverse_gnomonic i) e) ▸ hy)
    have h := out outside
    rw [sphereSupport_gnomonic,sphereSupport_gnomonic] at h
    exact mul_left_cancel₀ (chartVector_inv_pos i x).ne' h

/-- A second body pair realizes an arbitrary representative throughout the requested compact region. -/
theorem compactly_mask_chart (i : Fin (n+1)) (K L : Body (n+1)) {C : Set (Space n)} (compact : IsCompact C) :
    ∃ P Q : Body (n+1), EqOn (chartFunction i P) (chartFunction i K) C ∧
      EqOn (chartFunction i Q) (chartFunction i L) C ∧
      EqOn (sphereSupport P) (sphereSupport Q) (range (gnomonic i))ᶜ := by
  obtain ⟨r,hr,cover⟩ := compact.isBounded.subset_ball_lt 0 (0:Space n)
  obtain ⟨P,Q,p,q,out,_⟩ := masked_chart_pairs i K L hr (show r<r+1 by linarith)
  exact ⟨P,Q,p.mono cover,q.mono cover,out.mono (compl_subset_compl.mpr (image_subset_range ..))⟩

end AFEquality.Extrusion
