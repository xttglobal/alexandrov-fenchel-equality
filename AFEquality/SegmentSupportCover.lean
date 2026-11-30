/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChartAreaDomination
import AFEquality.EssentialSegments
import AFEquality.Sufficiency

/-! The ball mixed area support with a polytopal reference is detected by
segments within that reference. The argument uses independent segments in
the exposed faces. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory FacetMatrix FacetMatrix.SimpleFacetChart
open scoped RealInnerProductSpace
variable {m n : ℕ}

theorem isPolytope_segmentBody (a b : Space n) : IsPolytope (segmentBody a b) :=
  ⟨{a,b},Set.toFinite _,(convexHull_pair a b).symm⟩

theorem quadraticArea_comm (D : Fin m → Body (m+3)) (X Y : Body (m+3)) :
    quadraticArea D X Y = quadraticArea D Y X := by
  letI : IsFiniteMeasure (quadraticArea D X Y) := (mixedAreaMeasure_represents _).1
  letI : IsFiniteMeasure (quadraticArea D Y X) := (mixedAreaMeasure_represents _).1
  apply measure_ext_support
  intro T
  unfold quadraticArea
  rw [(mixedAreaMeasure_represents _).2 T,(mixedAreaMeasure_represents _).2 T]
  change _ * afVolume T X (Fin.cons Y D) = _ * afVolume T Y (Fin.cons X D)
  rw [afVolume_comm T X,swap_first_third X T Y,afVolume_comm Y T]

theorem quadraticArea_support_subset_ball (D : Fin m → Body (m+3)) (X Y : Body (m+3)) :
    (quadraticArea D X Y).support ⊆ (quadraticArea D X (ballBody _)).support := by
  rw [quadraticArea_comm D X Y,quadraticArea_comm D X (ballBody _)]
  exact area_support_subset_ball (fun Z => quadraticArea D Z X) (fun _ => mixedAreaMeasure_represents _) Y

private theorem projected_segment_inside_face (H : Body (n+1)) (u : Sphere (n+1)) {x y : Space (n+1)}
    (hx : x ∈ exposedFace H u.val) (hy : y ∈ exposedFace H u.val) :
    projectedFace (segmentBody x y) u = segmentBody (tangentCoordinates u x) (tangentCoordinates u y) := by
  let T := segmentBody x y
  have sub : (T : Set (Space (n+1))) ⊆ exposedFace H u.val :=
    ((isExposed_exposedFace H u.val).convex H.convex).segment_subset hx hy
  have same : h T u.val = h H u.val := le_antisymm
    ((support_le _ _).mpr (fun z hz => (sub hz).2.le))
    (hx.2 ▸ le_support T (innerSL ℝ u.val) (left_mem_segment ℝ x y))
  have whole : exposedFace T u.val = (T : Set (Space (n+1))) :=
    Subset.antisymm (fun _ hz => hz.1) (fun z hz => ⟨hz,(sub hz).2.trans same.symm⟩)
  apply SetLike.coe_injective
  rw [coe_projectedFace_eq_image_tangentCoordinates,whole]
  exact image_segment ℝ (tangentCoordinates u).toAffineMap x y

private theorem positive_face_segment (H W : Body (m+3)) (D : Fin m → Body (m+3)) (u : Sphere (m+3))
    (pos : 0 < facePair D H W u) :
    ∃ a ∈ H, ∃ b ∈ H, 0 < facePair D (segmentBody a b) W u := by
  let F : Fin (m+2) → Body (m+2) := Fin.cons (projectedFace H u)
    (Fin.cons (projectedFace W u) (fun j => projectedFace (D j) u))
  obtain ⟨p,q,sub,positive⟩ := positive_segments_of_essential F (essentialCollection_of_mixedVolume_pos F pos)
  have one : p 0 ∈ (projectedFace H u : Set _) := sub 0 (left_mem_segment ℝ _ _)
  have two : q 0 ∈ (projectedFace H u : Set _) := sub 0 (right_mem_segment ℝ _ _)
  rw [coe_projectedFace_eq_image_tangentCoordinates] at one two
  obtain ⟨a,ha,pa⟩ := one
  obtain ⟨b,hb,qb⟩ := two
  refine ⟨a,ha.1,b,hb.1,?_⟩
  unfold facePair
  rw [projected_segment_inside_face H u ha hb,pa,qb]
  apply positive.trans_le
  apply mixedVolume_monotone
  intro j
  exact Fin.cases (Subset.rfl) (fun k => sub k.succ) j

/-- Agreement on the ball mixed-area support for every segment contained in
H implies agreement on the entire ball support for H itself. -/
theorem zero_on_ball_support_of_segments (H : Body (m+3)) (D : Fin m → Body (m+3))
    (pH : IsPolytope H) (pD : ∀ j, IsPolytope (D j)) (f : C(Sphere (m+3),ℝ))
    (onSeg : ∀ a ∈ H, ∀ b ∈ H, ∀ z ∈ (quadraticArea D (segmentBody a b) (ballBody _)).support, f z = 0) :
    ∀ z ∈ (quadraticArea D H (ballBody _)).support, f z = 0 := by
  classical
  let μ (W : Body (m+3)) := mixedAreaMeasure (Fin.cons W (Fin.cons H D))
  let F := f^2
  have cont : Continuous (fun W => ∫ z, F z ∂(μ W)) := (FiniteMeasure.continuous_integral_continuousMap F).comp
    ((continuous_mixedArea_family _ mixedAreaMeasure_represents).comp (continuous_pi
      (fun i => Fin.cases continuous_id (fun _ => continuous_const) i)))
  have visible (X W : Body (m+3)) (pX : IsPolytope X) (pW : IsPolytope W) (z : Sphere (m+3)) :
      z ∈ (quadraticArea D X W).support ↔ 0 < facePair D X W z := by
    obtain ⟨ν,repr,supp⟩ := polytopal_area_support (Fin.cons X (Fin.cons W D))
      (Fin.cases pX (Fin.cases pW pD))
    rw [quadraticArea,(mixedAreaMeasure_represents _).unique repr,supp]
    exact (facePair_eq_weight D X W z) ▸ Iff.rfl
  have zero (W : Body (m+3)) (pW : IsPolytope W) : ∫ z, F z ∂(μ W) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Measure.support_mem_ae (μ := (μ W).toMeasure)] with z hz
    change z ∈ (quadraticArea D W H).support at hz
    rw [quadraticArea_comm D W H] at hz
    obtain ⟨a,ha,b,hb,positive⟩ := positive_face_segment H W D z ((visible H W pH pW z).mp hz)
    have mem := (visible (segmentBody a b) W (isPolytope_segmentBody ..) pW z).mpr positive
    change f z ^ 2 = 0
    rw [onSeg a ha b hb z (quadraticArea_support_subset_ball D _ _ mem)]
    norm_num
  have eq : EqOn (fun W => ∫ z, F z ∂(μ W)) (fun _ => (0:ℝ)) {W | IsPolytope W} :=
    fun W hW => zero W hW
  let B := ballBody (m+3)
  have integralB : ∫ z, F z ∂(μ B) = 0 := eq.closure cont continuous_const (dense_polytopes _ B)
  have ae := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (f z))
    (F.continuous.integrable_of_hasCompactSupport (μ := (μ B).toMeasure) (HasCompactSupport.of_compactSpace _))).mp integralB
  intro z hz
  rw [quadraticArea_comm] at hz
  have val : F z = 0 := Measure.support_subset_of_isClosed (isClosed_eq F.continuous continuous_const) ae hz
  exact sq_eq_zero_iff.mp val

end AFEquality
