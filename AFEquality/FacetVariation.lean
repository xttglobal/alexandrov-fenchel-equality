/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SupportDetermination
import AFEquality.PolytopalFacetChart

noncomputable section
namespace AFEquality.FacetMatrix
open Set
open scoped RealInnerProductSpace Pointwise
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A contact of two faces on the refining polytope survives on any coarser
body. The vertex maximizing the sum of the two normals maximizes both. -/
theorem contact_of_refines_simple (K P : Body n) (u : ι → Space n) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion u b)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Injective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫))
    (hp : faceRefines K P) {v w : Space n} (hit : (exposedFace K v ∩ exposedFace K w).Nonempty) :
    (exposedFace P v ∩ exposedFace P w).Nonempty := by
  have hF := isExposed_exposedFace K (v+w)
  obtain ⟨x,hx⟩ := (hF.isCompact K.isCompact).extremePoints_nonempty (exposedFace_nonempty K (v+w))
  have xext := hF.isExtreme.extremePoints_subset_extremePoints hx
  have eq := hx.1.2
  rw [inner_add_left, (exposedFaces_meet_iff K v w).mp hit] at eq
  have h1 : ⟪v,x⟫ ≤ h K v := le_support K (innerSL ℝ v) hx.1.1
  have h2 : ⟪w,x⟫ ≤ h K w := le_support K (innerSL ℝ w) hx.1.1
  have xv : x ∈ exposedFace K v := ⟨hx.1.1,by linarith⟩
  have xw : x ∈ exposedFace K w := ⟨hx.1.1,by linarith⟩
  have hw := sum_active_exposes_vertex K u b he hx.1.1 (simple x xext)
  obtain ⟨z,hz⟩ := exposedFace_nonempty P (∑ i ∈ activeSet u b x, u i)
  exact ⟨z,coarse_face_contains_vertex_normal_cone K P hp hw hz xv,
    coarse_face_contains_vertex_normal_cone K P hp hw hz xw⟩

/-- Moving one support height outward enlarges each other exposed facet within
its fixed supporting hyperplane. For facets meeting the moved one, their
projected support in the direction of that facet increases by exactly one. -/
theorem basis_facet_variation (K X : Body (n+1)) (u : ι → Sphere (n+1))
    (b : ι → ℝ) (he : (K : Set _) = supportRegion (fun i => (u i).val) b)
    (simple : ∀ x ∈ (K : Set (Space (n+1))).extremePoints ℝ,
      Function.Injective (fun y : Space (n+1) => fun i : activeSet (fun i => (u i).val) b x => ⟪(u i).val,y⟫))
    (href : faceRefines K X) {a : ℝ} (ha : 0 < a) (j : ι)
    (coord : ∀ i, h X (u i).val = (if i=j then 1 else 0) + a*h K (u i).val)
    (i : ι) (hij : i ≠ j) :
    ((a • projectedFace K (u i) : Body n) : Set _) ⊆ (projectedFace X (u i) : Set (Space n)) ∧
    ((exposedFace K (u i).val ∩ exposedFace K (u j).val).Nonempty →
      h (projectedFace X (u i)) (tangentCoordinates (u i) (u j).val) =
      1 + h (a • projectedFace K (u i)) (tangentCoordinates (u i) (u j).val)) := by
  have hX := supportRegion_of_coarser_fan K X _ _ he simple href
  have expand : ((a • K : Body (n+1)) : Set _) ⊆ (X : Set (Space (n+1))) := by
    rintro _ ⟨z,hz,rfl⟩
    apply hX.symm.subset
    intro k
    change ⟪(u k).val,a • z⟫ ≤ h X (u k).val
    rw [real_inner_smul_right,coord]
    have bound := mul_le_mul_of_nonneg_left (le_support K (innerSL ℝ (u k).val) hz) ha.le
    change a*⟪(u k).val,z⟫ ≤ a*h K (u k).val at bound
    split <;> linarith
  have hei : h X (u i).val = h (a • K) (u i).val := by simp [coord,hij,h_smul ha.le]
  constructor
  · rw [← projectedFace_smul _ _ ha, coe_projectedFace_eq_image_tangentCoordinates]
    intro z hz
    rw [coe_projectedFace_eq_image_tangentCoordinates]
    apply image_mono _ hz
    intro y hy
    exact ⟨expand hy.1,hy.2.trans hei.symm⟩
  · intro meet
    have meet' := contact_of_refines_simple K X _ _ he simple href meet
    rw [projectedFace_support_at_meeting_normal X _ _ meet', h_smul ha.le,
      projectedFace_support_at_meeting_normal K _ _ meet, coord, coord]
    simp [hij]
    ring

end AFEquality.FacetMatrix
