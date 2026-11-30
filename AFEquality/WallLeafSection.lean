/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallLeafFrame
import AFEquality.WallLeafMass
import AFEquality.TouchingProjection

/-! Passage from a three-dimensional chart with a segment entry to its
two-dimensional section, in an orthonormal frame adapted to the plane. -/

noncomputable section
namespace AFEquality.Extrusion.WallLeaf
open Set MeasureTheory Function
open scoped RealInnerProductSpace Pointwise NNReal ENNReal

private theorem liftVector (x : Space 2) :
    chartVector 0 (plane x) = insertZero (1 : Fin 4) (chartVector 0 x) := by
  ext j
  fin_cases j
  · rfl
  · change (0:ℝ)-0=0; exact sub_zero _
  · rfl
  · rfl

theorem planar_chart (K : Body 4) (x : Space 2) :
    chartFunction 0 (project 1 K) x = chartFunction 0 K (plane x) := by
  simp only [chartFunction,h_project,liftVector]

private theorem sphere_square (x : Space 2) :
    gnomonic 0 (plane x) = equator (1 : Fin 4) (gnomonic 0 x) := by
  apply Subtype.ext
  change ‖chartVector 0 (plane x)‖⁻¹ • chartVector 0 (plane x) =
    insertZero 1 (‖chartVector 0 x‖⁻¹ • chartVector 0 x)
  rw [liftVector,norm_insertZero,map_smul]

private theorem equator_inj : Injective (equator (1 : Fin 4)) := by
  intro a b e
  apply Subtype.ext
  simpa only [equator,drop_insertZero] using congrArg
    (fun z : Sphere 4 => dropCoordinate 1 z.val) e

/-- With the segment in the first slot, its length divided by three is the
factor for the planar mixed measure of the projected partners. -/
theorem segment_chart (k : ℝ≥0) (B : Fin 2 → Body 4) {E : Set (Space 2)} (me : MeasurableSet E) :
    bodyChartMeasure 0 (Fin.cons (axisSegment 1 k) B) (plane '' E) =
      (k / 3 : ℝ≥0) • bodyChartMeasure 0 (project 1 ∘ B) E := by
  let μ := (mixedAreaMeasure (project 1 ∘ B)).toMeasure
  let H := gnomonic 0 '' E
  let G := gnomonic 0 '' (plane '' E)
  have hG : MeasurableSet G := (measurableEmbedding_gnomonic 0).measurableSet_image.mpr
    (plane_embedding.measurableEmbedding.measurableSet_image.mpr me)
  have hH : MeasurableSet H := (measurableEmbedding_gnomonic 0).measurableSet_image.mpr me
  have pre : equator (1 : Fin 4) ⁻¹' G = H := by
    have images : G = equator (1 : Fin 4) '' H := by
      rw [show G = _ from image_image ..,show equator (1 : Fin 4) '' H = _ from image_image ..]
      exact image_congr fun x _ => sphere_square x
    rw [images,equator_inj.preimage_image]
  have weight (u : Sphere 3) : chartWeight 0 (equator (1 : Fin 4) u) = chartWeight 0 u := by
    change Real.toNNReal (-((insertZero 1 u.val) 0)) = _
    rfl
  have area := (mixedAreaMeasure_represents (Fin.cons (axisSegment (1 : Fin 4) k) B)).unique
    (areaMeasure_axisSegment 1 k B (mixedAreaMeasure_represents _))
  norm_num only [Nat.cast_ofNat,show (2:ℝ≥0)+1=3 by norm_num] at area
  unfold bodyChartMeasure
  rw [(measurableEmbedding_gnomonic 0).comap_apply,(measurableEmbedding_gnomonic 0).comap_apply]
  change (mixedAreaMeasure (Fin.cons (axisSegment 1 k) B)).toMeasure.withDensity
    (fun u => (chartWeight 0 u : ℝ≥0∞)) G = _ • μ.withDensity (fun u => (chartWeight 0 u : ℝ≥0∞)) H
  rw [area,← Measure.coe_nnreal_smul,withDensity_smul_measure,Measure.smul_apply,withDensity_apply _ hG,withDensity_apply _ hH,
    setLIntegral_map hG (chartWeight 0).continuous.measurable.coe_nnreal_ennreal (continuous_equator 1).measurable,pre]
  simp only [weight]
  rfl

/-- Chart fibers of the translated segment realize every kink interval,
including zero length. -/
def hingeBody (q : Space 3) (k : ℝ≥0) : Body 4 :=
  axisSegment 1 k + pointBody (insertZero 0 q)

theorem hinge_fiber (q : Space 3) (k : ℝ≥0) (x : Space 2) :
    chartSlopeFiber 0 (hingeBody q k) (plane x) =
      (fun t : ℝ => q + t • normal) '' Icc 0 (k:ℝ) := by
  let K := axisSegment (1 : Fin 4) k
  let v := chartVector 0 (plane x)
  have perp : v 1 = 0 := by rw [show v = _ from liftVector x]; simp [insertZero]
  have orth (z : Space 4) (hz : z ∈ K) : ⟪v,z⟫ = 0 := by
    obtain ⟨t,_,rfl⟩ := hz
    change ⟪v,t • EuclideanSpace.single (1 : Fin 4) 1⟫ = 0
    simp [real_inner_smul_right,EuclideanSpace.inner_single_right,perp]
  obtain ⟨w,hw⟩ := exposedFace_nonempty K v
  have zero : h K v = 0 := hw.2.symm.trans (orth _ hw.1)
  have face : exposedFace K v = (K : Set _) := by
    ext z; exact ⟨And.left,fun hz => ⟨hz,(orth _ hz).trans zero.symm⟩⟩
  have singleton : exposedFace (pointBody (insertZero 0 q)) v = {insertZero 0 q} := by
    ext z
    change (z ∈ ({_} : Set _) ∧ ⟪v,z⟫ = _) ↔ z ∈ ({_} : Set _)
    exact ⟨And.left,fun hz => ⟨hz,hz ▸ (h_point ..).symm⟩⟩
  have axis (t : ℝ) : dropCoordinate (0 : Fin 4) (t • EuclideanSpace.single 1 1) = t • normal := by
    rw [map_smul]; congr 1; ext j; fin_cases j <;> simp [dropCoordinate,normal]
  change dropCoordinate 0 '' exposedFace (K+pointBody _) v = _
  rw [exposedFace_add,face,singleton,Set.image_add,Set.image_singleton,drop_insertZero]
  ext z
  constructor
  · rintro ⟨_,⟨_,⟨t,ht,rfl⟩,rfl⟩,z,hz,rfl⟩
    have hzq : z = q := hz
    subst z
    exact ⟨t,ht,(add_comm ..).trans (congrArg (· + q) (axis t).symm)⟩
  · rintro ⟨t,ht,rfl⟩
    refine ⟨_,⟨_,⟨t,ht,rfl⟩,rfl⟩,q,rfl,?_⟩
    change dropCoordinate 0 (t • EuclideanSpace.single 1 1) + q = q + t • normal
    rw [axis,add_comm]

theorem hinge_chart (q : Space 3) (k : ℝ≥0) (B : Fin 2 → Body 4) {E : Set (Space 2)} (me : MeasurableSet E) :
    bodyChartMeasure 0 (Fin.cons (hingeBody q k) B) (plane '' E) =
      (k / 3 : ℝ≥0) • bodyChartMeasure 0 (project 1 ∘ B) E := by
  rw [← segment_chart k B me]
  have area : (mixedAreaMeasure (Fin.cons (hingeBody q k) B)).toMeasure =
      (mixedAreaMeasure (Fin.cons (axisSegment 1 k) B)).toMeasure := by
    apply measure_ext_support
    intro T
    rw [(mixedAreaMeasure_represents _).2,(mixedAreaMeasure_represents _).2]
    congr 1
    exact afVolume_translate_right T _ B _
  unfold bodyChartMeasure chartWeightedMeasure
  simp only [area]

end AFEquality.Extrusion.WallLeaf
