/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CapSupportLift
import AFEquality.CompactChartChange

/-! Local maximum principle on the mixed support of the ball and the
remaining references. This is the separating-affine-function step, using
the cap comparison for the canonical body measures. -/

noncomputable section
namespace AFEquality.Extrusion
open Set Metric MeasureTheory Module
open scoped RealInnerProductSpace

theorem annular_affine_bound {m : ℕ} (i : Fin (m+2)) (K : Body (m+2)) (C : Fin m → Body (m+2))
    (p : Space (m+1) →L[ℝ] ℝ) (b : ℝ) {r R : ℝ} (hr : 0 < r) (ltR : r < R)
    (zero : (mixedAreaMeasure (Fin.cons K C)).toMeasure (gnomonic i '' ball 0 r)=0)
    (bound : ∀ y ∈ ball 0 R \ ball 0 r, gnomonic i y ∈
      (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support → p y+b ≤ chartFunction i K y)
    {x : Space (m+1)} (hx : x ∈ ball 0 r)
    (mem : gnomonic i x ∈ (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support) :
    p x+b ≤ chartFunction i K x := by
  let μ (A : Body (m+2)) := (mixedAreaMeasure (Fin.cons A C)).toMeasure
  let M := (μ (ballBody _)).support
  obtain ⟨a,ev⟩ := exists_chart_affine_point i p b
  let Q := hullPair K (pointBody a)
  let pole := gnomonic i 0
  let D := ball (0 : Space (m+1)) r
  let G := gnomonic i '' D
  obtain ⟨B,full,inner,outer⟩ := mask_caps K Q pole (capThreshold_pos R) (capThreshold_strictAnti hr.le ltR)
  let A := hullPair K B
  let P := hullPair Q B
  have join (L T : Body (m+2)) : (L : Set (Space (m+2))) ∪ T ⊆ hullPair L T :=
    (subset_convexHull ℝ _).trans subset_closure
  have subA : (B : Set (Space (m+2))) ⊆ A := subset_union_right.trans (join K B)
  have subP : (B : Set (Space (m+2))) ⊆ P := subset_union_right.trans (join Q B)
  have incl : (A : Set (Space (m+2))) ⊆ P := by
    apply closure_minimal _ P.isCompact.isClosed
    apply convexHull_min _ P.convex
    exact union_subset ((subset_union_left.trans (join K (pointBody a))).trans (subset_union_left.trans (join Q B))) subP
  have chartQ (y) : chartFunction i Q y=max (chartFunction i K y) (p y+b) := by
    change h (hullPair K (pointBody a)) _=_
    rw [h_hullPair,h_point,ev]; rfl
  have on (y : Space (m+1)) (hy : y ∈ D) :
      chartFunction i A y=chartFunction i K y ∧ chartFunction i P y=chartFunction i Q y := by
    have cap := mem_image_of_mem (gnomonic i) hy
    change gnomonic i y ∈ gnomonic i '' ball 0 r at cap
    rw [gnomonic_ball_cap i hr] at cap
    obtain ⟨l,h⟩ := inner _ (show capThreshold r ≤ ⟪(gnomonic i y).val,pole.val⟫ from cap.le)
    rw [sphereSupport_gnomonic,sphereSupport_gnomonic] at l h
    exact ⟨mul_left_cancel₀ (chartVector_inv_pos i y).ne' l,mul_left_cancel₀ (chartVector_inv_pos i y).ne' h⟩
  let refs (L : Body (m+2)) : Fin (m+1) → Body (m+2) := Fin.cons L C
  have agree (j : Fin (m+1)) : EqOn (chartFunction i (refs A j)) (chartFunction i (refs K j)) D :=
    Fin.cases (fun y hy => (on y hy).1) (fun _ _ _ => rfl) j
  have localMass := mixedMass_eq_of_agree_near isOpen_univ isOpen_univ isOpen_ball (subset_univ _) (subset_univ _)
    (Subset.rfl : D ⊆ D) _ _ (fun j => convexOn_chartFunction i (refs A j))
    (fun j => convexOn_chartFunction i (refs K j)) convex_univ convex_univ agree
  have small : μ A G=0 := (mixed_chart_null_iff i (refs A) isOpen_ball).mp
    (localMass.trans ((mixed_chart_null_iff i (refs K) isOpen_ball).mpr zero))
  have height : EqOn (sphereSupport P) (sphereSupport A) (μ A).support := by
    intro w hw
    by_cases far : ⟪w.val,pole.val⟫ ≤ capThreshold R
    · exact (outer w far).2.trans (outer w far).1.symm
    have inR : w ∈ gnomonic i '' ball 0 R := by
      rw [gnomonic_ball_cap i (hr.trans ltR)]
      exact lt_of_not_ge far
    obtain ⟨y,hy,rfl⟩ := inR
    have out : y ∉ D := fun hy => ((Measure.mem_support_iff_forall _).mp hw G
      (((isOpenMap_gnomonic i) D isOpen_ball).mem_nhds (mem_image_of_mem _ hy))).ne' small
    have wM : gnomonic i y ∈ M := area_support_subset_ball μ (fun _ => mixedAreaMeasure_represents _) A hw
    have qeq : sphereSupport Q (gnomonic i y)=sphereSupport K (gnomonic i y) := by
      rw [sphereSupport_gnomonic,sphereSupport_gnomonic,chartQ,max_eq_left (bound y ⟨hy,out⟩ wM)]
    exact (h_hullPair Q B _).trans ((congrArg (fun z => max z (h B (gnomonic i y).val)) qeq).trans (h_hullPair K B _).symm)
  have aFull := full.mono (interior_mono subA)
  have hull : (interior (convexHull ℝ (A : Set (Space (m+2))))).Nonempty := by rwa [A.convex.convexHull_eq]
  have dim : m+1 ≤ finrank ℝ (affineSpan ℝ (A : Set (Space (m+2)))).direction := by
    rw [affineSpan_eq_top_of_nonempty_interior hull,AffineSubspace.direction_top,finrank_top,finrank_euclideanSpace_fin]
    omega
  have eq := area_eq_of_enlargement_on_support C A P incl (full.mono (interior_mono subP)) dim height
  have qeq := enlargement_eq_on_every_support C A P incl eq (ballBody _) mem
  rw [sphereSupport_gnomonic,sphereSupport_gnomonic,(on x hx).1,(on x hx).2,chartQ] at qeq
  exact (le_max_right ..).trans_eq (mul_left_cancel₀ (chartVector_inv_pos i x).ne' qeq)

end AFEquality.Extrusion
