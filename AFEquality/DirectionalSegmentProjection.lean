/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SegmentInequality
import AFEquality.SegmentMeasure
import AFEquality.PrescribedFacetNormals

noncomputable section
namespace AFEquality
open Set MeasureTheory
open scoped NNReal RealInnerProductSpace Pointwise
variable {n m : ℕ}

theorem tangent_body_as_coordinate_projection (u : Sphere (n+1)) (K : Body (n+1)) :
    linearImage (tangentCoordinates u) K = Extrusion.project 0 (Orthogonal.body (rotateNormal u) K) := by
  apply SetLike.coe_injective
  change tangentCoordinates u '' (K : Set _) = Extrusion.dropCoordinate 0 '' ((rotateNormal u) '' (K : Set _))
  rw [image_image]
  rfl

private theorem rotate_unit_segment (u : Sphere (n+1)) :
    Orthogonal.body (rotateNormal u) (segmentBody 0 u.val) = Extrusion.axisSegment 0 1 := by
  have eq : Orthogonal.body (rotateNormal u) (segmentBody 0 u.val) =
      segmentBody (rotateNormal u 0) (rotateNormal u u.val) :=
    SetLike.coe_injective (image_segment ℝ (rotateNormal u).toLinearEquiv.toAffineEquiv.toAffineMap _ _)
  rw [eq,map_zero,rotateNormal_self]
  apply SetLike.coe_injective
  let L := LinearMap.toSpanSingleton ℝ _ (EuclideanSpace.single (0 : Fin (n+1)) (1 : ℝ))
  change segment ℝ 0 (EuclideanSpace.single 0 1) = L '' Icc (0:ℝ) 1
  rw [← segment_eq_Icc (by norm_num : (0:ℝ) ≤ 1)]
  simpa [L] using (image_segment ℝ L.toAffineMap 0 (1:ℝ)).symm

/-- A segment in any unit direction projects the other arguments onto its
orthogonal hyperplane, in the same coordinates as projected exposed faces. -/
theorem mixedVolume_unitSegment (u : Sphere (n+1)) (C : Fin n → Body (n+1)) :
    ((n+1:ℕ):ℝ)*mixedVolume (Fin.cons (segmentBody 0 u.val) C) =
      mixedVolume (fun i => linearImage (tangentCoordinates u) (C i)) := by
  rw [← Orthogonal.mixedVolume_body (rotateNormal u) (Fin.cons (segmentBody 0 u.val) C),
    Fin.comp_cons,rotate_unit_segment,Extrusion.mixedVolume_axisSegment]
  simp only [NNReal.coe_one,one_mul]
  apply congrArg mixedVolume
  funext i
  exact (tangent_body_as_coordinate_projection u (C i)).symm

def tangentEquator (u : Sphere (n+1)) : Sphere n → Sphere (n+1) :=
  Orthogonal.sphere (rotateNormal u).symm ∘ Extrusion.equator 0

theorem continuous_tangentEquator (u : Sphere (n+1)) : Continuous (tangentEquator u) :=
  (Orthogonal.continuous_sphere _).comp (Extrusion.continuous_equator _)

theorem support_tangentEquator (u : Sphere (n+1)) (K : Body (n+1)) (z : Sphere n) :
    sphereSupport K (tangentEquator u z) = sphereSupport (linearImage (tangentCoordinates u) K) z := by
  rw [tangent_body_as_coordinate_projection,← Extrusion.support_equator]
  change h K ((rotateNormal u).symm (Extrusion.equator 0 z).val) = h (Orthogonal.body (rotateNormal u) K) _
  have eq := Orthogonal.support_body (rotateNormal u).symm (Orthogonal.body (rotateNormal u) K) (Extrusion.equator 0 z).val
  simpa only [Orthogonal.body_symm] using eq

/-- Canonical mixed area with a segment is the appropriately scaled
equatorial image of the canonical projected mixed area. -/
theorem canonical_area_unitSegment (u : Sphere (n+2)) (C : Fin n → Body (n+2)) :
    (mixedAreaMeasure (Fin.cons (segmentBody 0 u.val) C)).toMeasure =
      (1 / (n+1 : ℝ≥0)) • (mixedAreaMeasure (fun j => linearImage (tangentCoordinates u) (C j))).toMeasure.map (tangentEquator u) := by
  let π := linearImage (tangentCoordinates u)
  let μ := (mixedAreaMeasure (fun j => π (C j))).toMeasure
  have lower : IsMixedAreaMeasure (fun j => π (C j)) μ := mixedAreaMeasure_represents _
  letI : IsFiniteMeasure μ := lower.1
  apply (mixedAreaMeasure_represents _).unique
  change IsMixedAreaMeasure _ ((1 / (n+1 : ℝ≥0)) • μ.map (tangentEquator u))
  refine ⟨inferInstance,fun K => ?_⟩
  rw [integral_smul_nnreal_measure,integral_map_of_stronglyMeasurable (continuous_tangentEquator u).measurable
    (sphereSupport K).continuous.stronglyMeasurable]
  simp_rw [support_tangentEquator]
  rw [lower.2]
  change _ = ((n+2:ℕ):ℝ)*afVolume K (segmentBody 0 u.val) C
  rw [afVolume_comm]
  change _ = ((n+2:ℕ):ℝ)*mixedVolume (Fin.cons (segmentBody 0 u.val) (Fin.cons K C))
  rw [mixedVolume_unitSegment]
  have eq : (fun j => π ((Fin.cons K C : Fin (n+1) → Body (n+2)) j)) = Fin.cons (π K) (fun j => π (C j)) :=
    funext fun j => Fin.cases rfl (fun _ => rfl) j
  change _ = mixedVolume (fun j => π ((Fin.cons K C : Fin (n+1) → Body (n+2)) j))
  rw [eq]
  simp only [NNReal.smul_def,NNReal.coe_div,NNReal.coe_one,NNReal.coe_add,NNReal.coe_natCast,Nat.cast_add,
    Nat.cast_one,smul_eq_mul]
  field_simp <;> rfl

/-- Ambient nullity gives the primitive pairing on every orthogonal
projection, for arbitrary compact convex bodies. -/
theorem primitive_on_every_projection (H X Y : Body (m+3)) (D : Fin m → Body (m+3))
    (null : ∀ T, afVolume T X (Fin.cons H D) = afVolume T Y (Fin.cons H D)) (u : Sphere (m+3)) :
    let π := linearImage (tangentCoordinates u)
    afVolume (π X) (π H) (fun j => π (D j)) = afVolume (π Y) (π H) (fun j => π (D j)) := by
  let π := linearImage (tangentCoordinates u)
  have form (Z : Body (m+3)) : ((m+3:ℕ):ℝ)*afVolume (segmentBody 0 u.val) Z (Fin.cons H D) =
      afVolume (π Z) (π H) (fun j => π (D j)) := by
    have f := mixedVolume_unitSegment u (Fin.cons Z (Fin.cons H D))
    exact f.trans (congrArg mixedVolume (funext fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j))
  exact (form X).symm.trans ((congrArg (fun a : ℝ => ((m+3:ℕ):ℝ)*a) (null _)).trans (form Y))

end AFEquality
