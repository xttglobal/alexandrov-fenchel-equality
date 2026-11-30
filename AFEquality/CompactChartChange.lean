/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChartCapGeometry

/-! Realizing a compactly supported convex change in a chart by two nested
full-dimensional bodies with identical supports outside the chart cap. -/

noncomputable section
namespace AFEquality.Extrusion
open Set Metric MeasureTheory Module
open scoped RealInnerProductSpace

theorem ordered_chart_realization {n : ℕ} (i : Fin (n+1)) (F G : Space n → ℝ)
    (f : ConvexOn ℝ univ F) (g : ConvexOn ℝ univ G) {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (le : ∀ x ∈ ball 0 R, F x ≤ G x) (same : EqOn F G (ball 0 R \ ball 0 r)) :
    ∃ K P : Body (n+1), (K : Set (Space (n+1))) ⊆ P ∧
      (interior (K : Set (Space (n+1)))).Nonempty ∧ (interior (P : Set (Space (n+1)))).Nonempty ∧
      EqOn (chartFunction i K) F (ball 0 r) ∧ EqOn (chartFunction i P) G (ball 0 r) ∧
      EqOn (sphereSupport K) (sphereSupport P) (gnomonic i '' ball 0 r)ᶜ := by
  have pos := hr.trans hR
  have ne : (closedBall (0 : Space n) R).Nonempty := ⟨0,mem_closedBall_self pos.le⟩
  obtain ⟨K₀,_,repK⟩ := exists_body_chart_eqOn i isOpen_univ (isCompact_closedBall 0 R) (subset_univ _) f ne
  obtain ⟨P₀,_,repP⟩ := exists_body_chart_eqOn i isOpen_univ (isCompact_closedBall 0 R) (subset_univ _) g ne
  let u := gnomonic i 0
  obtain ⟨B,full,inner,outer⟩ := mask_caps K₀ P₀ u (capThreshold_pos R) (capThreshold_strictAnti hr.le hR)
  let K := hullPair K₀ B
  let T := hullPair P₀ B
  let P := hullPair K T
  have inc (L M : Body (n+1)) : (L : Set (Space (n+1))) ∪ M ⊆ hullPair L M :=
    (subset_convexHull ℝ _).trans subset_closure
  have sK : (B : Set (Space (n+1))) ⊆ K := subset_union_right.trans (inc K₀ B)
  have sP : (K : Set (Space (n+1))) ⊆ P := subset_union_left.trans (inc K T)
  have on {x : Space n} (hx : x ∈ ball 0 r) : chartFunction i K x = F x ∧ chartFunction i T x = G x := by
    have near := mem_image_of_mem (gnomonic i) hx
    rw [gnomonic_ball_cap i hr] at near
    obtain ⟨one,two⟩ := inner _ (show capThreshold r ≤ ⟪(gnomonic i x).val,u.val⟫ from near.le)
    rw [sphereSupport_gnomonic,sphereSupport_gnomonic] at one two
    have nz := (chartVector_inv_pos i x).ne'
    have inR := ball_subset_closedBall (ball_subset_ball hR.le hx)
    exact ⟨(mul_left_cancel₀ nz one).trans (repK inR),(mul_left_cancel₀ nz two).trans (repP inR)⟩
  refine ⟨K,P,sP,full.mono (interior_mono sK),full.mono (interior_mono (sK.trans sP)),
    fun _ hx => (on hx).1,?_,?_⟩
  · intro x hx
    change h (hullPair K T) _=_
    rw [h_hullPair]
    change max (chartFunction i K x) (chartFunction i T x) = G x
    rw [(on hx).1,(on hx).2,max_eq_right (le x (ball_subset_ball hR.le hx))]
  · intro w hw
    have eq : sphereSupport K w = sphereSupport T w := by
      by_cases out : ⟪w.val,u.val⟫ ≤ capThreshold R
      · exact (outer w out).1.trans (outer w out).2.symm
      have inR : w ∈ gnomonic i '' ball 0 R := (gnomonic_ball_cap i pos).symm ▸ lt_of_not_ge out
      obtain ⟨x,hx,rfl⟩ := inR
      have notr : x ∉ ball 0 r := fun h => hw ⟨x,h,rfl⟩
      have heights : sphereSupport K₀ (gnomonic i x) = sphereSupport P₀ (gnomonic i x) := by
        rw [sphereSupport_gnomonic,sphereSupport_gnomonic,repK (ball_subset_closedBall hx),
          repP (ball_subset_closedBall hx),same ⟨hx,notr⟩]
      change h (hullPair K₀ B) _=h (hullPair P₀ B) _
      rw [h_hullPair,h_hullPair]
      exact congrArg (fun z => max z _) heights
    change h K w.val=h (hullPair K T) w.val
    exact (max_eq_left eq.ge).symm.trans (h_hullPair K T w.val).symm

/-- The representing bodies of a compact change have identical mixed area
measures, and their heights agree on every replacement-body support. -/
theorem compact_chart_change_representatives {m : ℕ} (i : Fin (m+2)) (C : Fin m → Body (m+2))
    (F G : Space (m+1) → ℝ) (f : ConvexOn ℝ univ F) (g : ConvexOn ℝ univ G)
    {r R : ℝ} (hr : 0 < r) (hR : r < R) (le : ∀ x ∈ ball 0 R, F x ≤ G x)
    (same : EqOn F G (ball 0 R \ ball 0 r))
    (null : mixedMongeAmpereMass univ (ball 0 r) (Fin.cons F (fun j => chartFunction i (C j)))=0) :
    ∃ P : Body (m+2), EqOn (chartFunction i P) G (ball 0 r) ∧
      (mixedAreaMeasure (Fin.cons P C) : Measure _) (gnomonic i '' ball 0 r) = 0 ∧
      ∀ (L : Body (m+2)) (x : Space (m+1)), x ∈ ball 0 r →
        gnomonic i x ∈ (mixedAreaMeasure (Fin.cons L C) : Measure _).support → F x=G x := by
  obtain ⟨K,P,inc,fK,fP,repK,repP,eq⟩ := ordered_chart_realization i F G f g hr hR le same
  let T : Fin (m+1) → Body (m+2) := Fin.cons K C
  let D := ball (0 : Space (m+1)) r
  let H : Fin (m+1) → Space (m+1) → ℝ := Fin.cons F (fun j => chartFunction i (C j))
  have cv (j) : ConvexOn ℝ univ (H j) := Fin.cases f (fun _ => convexOn_chartFunction i _) j
  have agree (j) : EqOn (chartFunction i (T j)) (H j) D :=
    Fin.cases repK (fun _ _ _ => rfl) j
  have mass := mixedMass_eq_of_agree_near isOpen_univ isOpen_univ isOpen_ball (subset_univ _) (subset_univ _)
    (Subset.rfl : D ⊆ D) _ H (fun _ => convexOn_chartFunction i _) cv convex_univ convex_univ agree
  have zero := (mixed_chart_null_iff i T isOpen_ball).mp (mass.trans null)
  have dimK : m+1 ≤ finrank ℝ (affineSpan ℝ (K : Set (Space (m+2)))).direction := by
    have full : (interior (convexHull ℝ (K : Set (Space (m+2))))).Nonempty := by
      rwa [K.convex.convexHull_eq]
    rw [affineSpan_eq_top_of_nonempty_interior full,AffineSubspace.direction_top,finrank_top,finrank_euclideanSpace_fin]
    omega
  have on : EqOn (sphereSupport P) (sphereSupport K) (mixedAreaMeasure T : Measure _).support := by
    intro w hw
    apply Eq.symm (eq ?_)
    intro mem
    exact ((Measure.mem_support_iff_forall _).mp hw _ (((isOpenMap_gnomonic i) D isOpen_ball).mem_nhds mem)).ne' zero
  have e := area_eq_of_enlargement_on_support C K P inc fP dimK on
  refine ⟨P,repP,by rw [e]; exact zero,?_⟩
  intro L x hx supp
  have atX := enlargement_eq_on_every_support C K P inc e L supp
  rw [sphereSupport_gnomonic,sphereSupport_gnomonic,repK hx,repP hx] at atX
  exact (mul_left_cancel₀ (chartVector_inv_pos i x).ne' atX).symm

end AFEquality.Extrusion
