/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ProjectedSimpleChart
import AFEquality.LinearImages
import AFEquality.SegmentMeasure

noncomputable section
namespace AFEquality.FacetMatrix
open Set MeasureTheory
open scoped Pointwise RealInnerProductSpace
variable {n : ℕ}

/-- A flat polytopal disk orthogonal to a given unit vector supplies a
facet in that direction after Minkowski addition to any full-dimensional polytope. -/
theorem exists_flat_facet_polytope (u : Sphere (n+1)) :
    ∃ P : Body (n+1), IsPolytope P ∧ (0 : Space (n+1)) ∈ P ∧
      (interior (projectedFace P u : Set (Space n))).Nonempty := by
  obtain ⟨R,pR,cR⟩ := exists_centered_polytope n
  let L := (rotateNormal u).symm.toLinearMap.comp (Extrusion.insertZero (0 : Fin (n+1)))
  let P := linearImage L R
  have normal (x : Space n) : ⟪u.val,L x⟫ = 0 := by
    rw [← normalCoordinates_fst]
    change (rotateNormal u ((rotateNormal u).symm (Extrusion.insertZero 0 x))) 0 = 0
    simp [Extrusion.insertZero]
  have tangent (x : Space n) : tangentCoordinates u (L x) = x := by
    change Extrusion.dropCoordinate 0 (rotateNormal u ((rotateNormal u).symm (Extrusion.insertZero 0 x))) = x
    rw [LinearIsometryEquiv.apply_symm_apply,Extrusion.drop_insertZero]
  have contains : (0 : Space (n+1)) ∈ P := ⟨0,interior_subset cR,L.map_zero⟩
  have hP : h P u.val = 0 := le_antisymm ((support_le P _).2 (fun _ ⟨x,_,eq⟩ => eq ▸ (normal x).le))
    (by have h : ⟪u.val,0⟫ ≤ AFEquality.h P u.val := le_support P (innerSL ℝ u.val) contains
        simpa only [inner_zero_right] using h)
  have inc : (R : Set (Space n)) ⊆ (projectedFace P u : Set (Space n)) := by
    intro x hx
    rw [coe_projectedFace_eq_image_tangentCoordinates]
    exact ⟨L x,⟨⟨x,hx,rfl⟩,(normal x).trans hP.symm⟩,tangent x⟩
  obtain ⟨V,hV,eq⟩ := pR
  refine ⟨P,⟨L '' V,hV.image _,?_⟩,contains,⟨0,interior_mono inc cR⟩⟩
  change L '' (R : Set _) = _
  rw [eq,L.image_convexHull]

/-- Every finite collection of prescribed rays occurs among the
facet normals of a single centered full-dimensional simple polytope. -/
theorem exists_chart_with_normals (s : Finset (Sphere (n+1))) :
    ∃ (ι : Type) (ft : Fintype ι) (de : DecidableEq ι) (A : @SimpleFacetChart (n+1) ι ft de),
      ∀ u ∈ s, ∃ i, A.normal i = u := by
  classical
  have exist (t : Finset (Sphere (n+1))) : ∃ R : Body (n+1), IsPolytope R ∧
      (0 : Space (n+1)) ∈ interior (R : Set _) ∧ ∀ u ∈ t, (interior (projectedFace R u : Set (Space n))).Nonempty := by
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨R,p,c⟩ := exists_centered_polytope (n+1)
      exact ⟨R,p,c,by simp⟩
    | insert u t _ ih =>
      obtain ⟨R,pR,cR,faces⟩ := ih
      obtain ⟨P,pP,oP,fP⟩ := exists_flat_facet_polytope u
      refine ⟨P+R,pP.add pR,by simpa using mem_interior_body_add P R oP cR,?_⟩
      intro v hv
      rw [projectedFace_add]
      rcases Finset.mem_insert.mp hv with same|hv
      · subst v
        rw [add_comm]
        obtain ⟨x,hx⟩ := (projectedFace R u).nonempty
        obtain ⟨y,hy⟩ := fP
        exact ⟨x+y,mem_interior_body_add _ _ hx hy⟩
      · obtain ⟨x,hx⟩ := (projectedFace P v).nonempty
        obtain ⟨y,hy⟩ := faces v hv
        exact ⟨x+y,mem_interior_body_add _ _ hx hy⟩
  obtain ⟨R,pR,cR,faces⟩ := exist s
  obtain ⟨ι,ft,de,_,A,ref⟩ := exists_simple_facet_chart R pR cR
  refine ⟨ι,ft,de,A,fun u hu => ?_⟩
  have vol : 0 < bodyVolume (projectedFace R u) := ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior volume (faces u hu)).ne' (projectedFace R u).isCompact.measure_ne_top
  obtain ⟨i,hi,_⟩ := positive_facet_normal_in_range R A.normal (A.heights R)
    (supportRegion_of_coarser_fan A.body R _ (A.heights A.body) A.present
      (fun x hx => (A.simple x hx).1) ref) cR u vol.ne'
  exact ⟨i,hi⟩

end AFEquality.FacetMatrix
