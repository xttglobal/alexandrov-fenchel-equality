/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.EquatorialGluing

noncomputable section
namespace AFEquality
open Set MeasureTheory FacetMatrix FacetMatrix.SimpleFacetChart
open scoped RealInnerProductSpace NNReal
variable {m n : ℕ}

theorem tangent_ball (u : Sphere (n+1)) : linearImage (tangentCoordinates u) (ballBody _) = ballBody _ := by
  rw [tangent_body_as_coordinate_projection,Orthogonal.body_ball]
  apply SetLike.coe_injective
  change Extrusion.dropCoordinate 0 '' Metric.closedBall (0 : Space (n+1)) 1 = Metric.closedBall (0 : Space n) 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    let q := Extrusion.dropCoordinate 0 y
    change q ∈ Metric.closedBall 0 1
    apply mem_closedBall_zero_iff.mpr
    have bound := real_inner_le_norm (Extrusion.insertZero 0 q) y
    rw [Extrusion.inner_insertZero,Extrusion.norm_insertZero] at bound
    change ⟪q,q⟫ ≤ ‖q‖*‖y‖ at bound
    rw [real_inner_self_eq_norm_sq,pow_two] at bound
    rcases eq_or_ne q 0 with e | ne
    · simp [e]
    · exact (le_of_mul_le_mul_left bound (norm_pos_iff.mpr ne)).trans (mem_closedBall_zero_iff.mp hy)
  · intro hx
    exact ⟨Extrusion.insertZero 0 x,mem_closedBall_zero_iff.mpr ((Extrusion.norm_insertZero _ _).trans_le
      (mem_closedBall_zero_iff.mp hx)),Extrusion.drop_insertZero ..⟩

def liftTangent (u : Sphere (n+1)) (s : Space n) : Space (n+1) :=
  (rotateNormal u).symm (Extrusion.insertZero 0 s)

theorem inner_liftTangent (u : Sphere (n+1)) (z : Sphere n) (s : Space n) :
    ⟪(tangentEquator u z).val,liftTangent u s⟫ = ⟪z.val,s⟫ := by
  change ⟪(rotateNormal u).symm (Extrusion.insertZero 0 z.val),(rotateNormal u).symm (Extrusion.insertZero 0 s)⟫ = _
  rw [(rotateNormal u).symm.inner_map_map,Extrusion.inner_insertZero,Extrusion.drop_insertZero]

theorem inner_tangentEquator_normal (u : Sphere (n+1)) (z : Sphere n) :
    ⟪(tangentEquator u z).val,u.val⟫ = 0 := by
  change ⟪(rotateNormal u).symm (Extrusion.insertZero 0 z.val),u.val⟫ = 0
  rw [← (rotateNormal u).inner_map_map,LinearIsometryEquiv.apply_symm_apply,rotateNormal_self,
    Extrusion.inner_insertZero]
  have zero : Extrusion.dropCoordinate 0 (EuclideanSpace.single 0 (1:ℝ) : Space (n+1)) = 0 := by
    ext j
    simp [Extrusion.dropCoordinate,Fin.zero_succAbove,EuclideanSpace.single]
  rw [zero,inner_zero_right]

private theorem closed_on_slices (u : Sphere (m+3)) (D : Fin m → Body (m+3))
    (F : Set (Sphere (m+3))) (closed : IsClosed F)
    (on : ∀ z ∈ (mixedAreaMeasure (Fin.cons (ballBody _) (fun j => linearImage (tangentCoordinates u) (D j)))).toMeasure.support,
      tangentEquator u z ∈ F) :
    (quadraticArea D (segmentBody 0 u.val) (ballBody _)).support ⊆ F := by
  let π := linearImage (tangentCoordinates u)
  let C : Fin (m+1) → Body (m+3) := Fin.cons (ballBody _) D
  have proj : (fun i => π (C i)) = Fin.cons (ballBody _) (fun j => π (D j)) :=
    funext fun i => Fin.cases (tangent_ball u) (fun _ => rfl) i
  apply Measure.support_subset_of_isClosed closed
  change F ∈ ae (mixedAreaMeasure (Fin.cons (segmentBody 0 u.val) C)).toMeasure
  rw [canonical_area_unitSegment,show linearImage (tangentCoordinates u) = π from rfl,proj]
  apply Measure.ae_smul_measure_le
  apply (mem_ae_map_iff (continuous_tangentEquator u).measurable.aemeasurable closed.measurableSet).mpr
  exact Filter.mem_of_superset Measure.support_mem_ae fun z hz => on z hz

theorem orthogonal_on_segment_support (u : Sphere (m+3)) (D : Fin m → Body (m+3)) :
    ∀ z ∈ (quadraticArea D (segmentBody 0 u.val) (ballBody _)).support, ⟪z.val,u.val⟫ = 0 :=
  fun _ hz => closed_on_slices u D {z | ⟪z.val,u.val⟫ = 0}
    (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const)
    (fun w _ => inner_tangentEquator_normal u w) hz

theorem lift_translation_on_slice (u : Sphere (m+3)) (D : Fin m → Body (m+3))
    (X Y : Body (m+3)) (s : Space (m+2)) (on : ∀ z ∈
      (mixedAreaMeasure (Fin.cons (ballBody _) (fun j => linearImage (tangentCoordinates u) (D j)))).toMeasure.support,
      sphereSupport (linearImage (tangentCoordinates u) X) z - sphereSupport (linearImage (tangentCoordinates u) Y) z =
        ⟪z.val,s⟫) :
    ∀ z ∈ (quadraticArea D (segmentBody 0 u.val) (ballBody _)).support,
      sphereSupport X z - sphereSupport Y z = ⟪z.val,liftTangent u s⟫ := by
  intro z hz
  apply closed_on_slices u D {z | sphereSupport X z-sphereSupport Y z = ⟪z.val,liftTangent u s⟫}
    (isClosed_eq ((sphereSupport X).continuous.sub (sphereSupport Y).continuous)
      (continuous_subtype_val.inner continuous_const)) _ hz
  intro w hw
  change sphereSupport X (tangentEquator u w) - sphereSupport Y (tangentEquator u w) = _
  rw [support_tangentEquator,support_tangentEquator,inner_liftTangent]
  exact on w hw

end AFEquality
