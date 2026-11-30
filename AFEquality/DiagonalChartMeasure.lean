/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChartWeightedMeasure
import Mathlib.Topology.Compactness.SigmaCompact

/-! The diagonal spherical chart identity on every open set. Compact
exhaustion and the two estimates for slope images allow passage to arbitrary
compact convex bodies, including those of empty interior. -/

noncomputable section
namespace AFEquality.Extrusion
open Set Filter MeasureTheory
open scoped Topology

private theorem slopes_mono {n : ℕ} (φ : Space n → ℝ) {S T : Set (Space n)} (h : S ⊆ T) :
    euclideanSlopes φ S ⊆ euclideanSlopes φ T := by
  rintro p ⟨x,hx,hp⟩
  exact ⟨x,h hx,hp⟩

/-- Diagonal case of the chart mass formula in an open hemisphere chart. -/
theorem diagonal_chart_measure_open {m : ℕ} (i : Fin (m+2)) (K : Body (m+2))
    {D : Set (Space (m+1))} (hd : IsOpen D) :
    volume (euclideanSlopes (chartFunction i K) D) =
      (chartWeightedMeasure i (mixedAreaMeasure (fun _ : Fin (m+1) => K)) : Measure _) (gnomonic i '' D) := by
  obtain ⟨s,poly,hs⟩ := mem_closure_iff_seq_limit.mp ((dense_polytopes _) K)
  let F := chartFunction i
  let ν (P : Body (m+2)) := mixedAreaMeasure (fun _ : Fin (m+1) => P)
  let W (P : Body (m+2)) := chartWeightedMeasure i (ν P)
  have cv : Continuous ν := (continuous_mixedArea_family _ mixedAreaMeasure_represents).comp
    (continuous_pi fun _ => continuous_id)
  have tend : Tendsto (fun j => W (s j)) atTop (𝓝 (W K)) :=
    (((continuous_chartWeightedMeasure i).comp cv).tendsto K).comp hs
  have eq (j : ℕ) (O : Set (Space (m+1))) (hO : MeasurableSet (gnomonic i '' O)) :
      volume (euclideanSlopes (F (s j)) O) = (W (s j) : Measure _) (gnomonic i '' O) :=
    polytopal_chart_measure i _ (poly j) O hO
  have lower {O C : Set (Space (m+1))} (ho : IsOpen O) (hc : IsCompact C) (sub : O ⊆ C) :
      volume (euclideanSlopes (F K) O) ≤ (W K : Measure _) (gnomonic i '' C) := by
    have hcl := hc.of_isClosed_subset isClosed_closure (closure_minimal sub hc.isClosed)
    have gC := (hc.image (continuous_gnomonic i)).isClosed
    calc
      _ ≤ liminf (fun j => volume (euclideanSlopes (F (s j)) O)) atTop :=
        volume_slopeImage_open_le_liminf _ (continuous_joint_chartFunction i) (convexOn_chartFunction i) hs ho hcl
      _ ≤ liminf (fun j => (W (s j) : Measure _) (gnomonic i '' C)) atTop := by
        apply liminf_le_liminf (Eventually.of_forall fun j => ?_)
        rw [← eq j C gC.measurableSet]
        exact measure_mono (slopes_mono _ sub)
      _ ≤ limsup (fun j => (W (s j) : Measure _) (gnomonic i '' C)) atTop := liminf_le_limsup
      _ ≤ _ := FiniteMeasure.limsup_measure_closed_le_of_tendsto tend gC
  obtain ⟨B,compB,bound⟩ := chart_sequence_slope_bound i hs
  have upper {C O : Set (Space (m+1))} (hc : IsCompact C) (ho : IsOpen O)
      (sub : C ⊆ O) (hcl : IsCompact (closure O)) :
      (W K : Measure _) (gnomonic i '' C) ≤ volume (euclideanSlopes (F K) (closure O)) := by
    have gC := (hc.image (continuous_gnomonic i)).isClosed
    have gO := isOpenMap_gnomonic i O ho
    calc
      _ ≤ liminf (fun j => (W (s j) : Measure _) (gnomonic i '' O)) atTop :=
        measure_closed_le_liminf_open tend gC gO (image_mono sub)
      _ ≤ liminf (fun j => volume (euclideanSlopes (F (s j)) (closure O))) atTop := by
        apply liminf_le_liminf (Eventually.of_forall fun j => ?_)
        rw [← eq j O gO.measurableSet]
        exact measure_mono (slopes_mono _ subset_closure)
      _ ≤ limsup (fun j => volume (euclideanSlopes (F (s j)) (closure O))) atTop := liminf_le_limsup
      _ ≤ _ := limsup_volume_slopeImage_compact_le _ (continuous_joint_chartFunction i)
        (convexOn_chartFunction i) hs hcl compB.measure_lt_top.ne (fun j => bound j (closure O))
  letI : LocallyCompactSpace D := hd.locallyCompactSpace
  let E := CompactExhaustion.choice D
  let T (j : ℕ) := Subtype.val '' E j
  let V (j : ℕ) := Subtype.val '' interior (E j)
  have tc (j) : IsCompact (T j) := (E.isCompact j).image continuous_subtype_val
  have vo (j) : IsOpen (V j) := hd.isOpenMap_subtype_val _ isOpen_interior
  have vt (j) : V j ⊆ T j := image_mono interior_subset
  have tv (j) : T j ⊆ V (j+1) := image_mono (E.subset_interior_succ j)
  have vh (j) : closure (V j) ⊆ T j := closure_minimal (vt j) (tc j).isClosed
  have td (j) : T j ⊆ D := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have vm : Monotone V := fun _ _ h => image_mono (interior_mono (E.subset h))
  have cover : ⋃ j, V j = D := by
    apply Subset.antisymm (iUnion_subset fun j => (vt j).trans (td j))
    intro x hx
    obtain ⟨j,hj⟩ := E.exists_mem ⟨x,hx⟩
    exact mem_iUnion.mpr ⟨j+1,⟨⟨x,hx⟩,E.subset_interior_succ j hj,rfl⟩⟩
  have slopeCover : euclideanSlopes (F K) D = ⋃ j, euclideanSlopes (F K) (V j) := by
    apply Subset.antisymm _ (iUnion_subset fun j => slopes_mono _ ((vt j).trans (td j)))
    rintro p ⟨x,hx,hp⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (cover.symm ▸ hx)
    exact mem_iUnion.mpr ⟨j,x,hj,hp⟩
  have imageCover : gnomonic i '' D = ⋃ j, gnomonic i '' V j := by rw [← cover,image_iUnion]
  have sm : Monotone (fun j => euclideanSlopes (F K) (V j)) := fun _ _ h => slopes_mono _ (vm h)
  have gm : Monotone (fun j => gnomonic i '' V j) := fun _ _ h => image_mono (vm h)
  apply le_antisymm
  · rw [slopeCover,sm.measure_iUnion]
    exact iSup_le fun j => (lower (vo j) (tc j) (vt j)).trans (measure_mono (image_mono (td j)))
  · rw [imageCover,gm.measure_iUnion]
    apply iSup_le
    intro j
    calc
      _ ≤ (W K : Measure _) (gnomonic i '' T j) := measure_mono (image_mono (vt j))
      _ ≤ volume (euclideanSlopes (F K) (closure (V (j+1)))) :=
        upper (tc j) (vo _) (tv j) ((tc _).of_isClosed_subset isClosed_closure (vh _))
      _ ≤ _ := measure_mono (slopes_mono _ ((vh _).trans (td _)))

end AFEquality.Extrusion
