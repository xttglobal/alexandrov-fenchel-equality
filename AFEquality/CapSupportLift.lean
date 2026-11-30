/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CapEnlargement
import AFEquality.ChartCapGeometry

/-! Raising a support height in a cap while keeping a full-dimensional
body. This gives support propagation at a ray touching cone. -/

noncomputable section
namespace AFEquality.Extrusion
open Set Metric MeasureTheory Module
open scoped RealInnerProductSpace

private theorem thicken_separating_point {n : ℕ} (K : Body n) {u : Sphere n} {U : Set (Sphere n)}
    (openU : IsOpen U) {a : Space n} (gap : sphereSupport K u < ⟪u.val,a⟫)
    (out : ∀ w ∉ U, ⟪w.val,a⟫ < sphereSupport K w) :
    ∃ P : Body n, (K : Set (Space n)) ⊆ P ∧ (interior (P : Set (Space n))).Nonempty ∧
      sphereSupport K u < sphereSupport P u ∧ EqOn (sphereSupport P) (sphereSupport K) Uᶜ := by
  let f (w : Sphere n) := sphereSupport K w-⟪w.val,a⟫
  have cf : Continuous f := (sphereSupport K).continuous.sub (continuous_subtype_val.inner continuous_const)
  have margin : ∃ ε : ℝ, 0 < ε ∧ ∀ w ∉ U, ε ≤ f w := by
    by_cases ne : Uᶜ.Nonempty
    · obtain ⟨w,hw,low⟩ := openU.isClosed_compl.isCompact.exists_isMinOn ne cf.continuousOn
      exact ⟨f w,sub_pos.mpr (out w hw),fun _ h => low h⟩
    · exact ⟨1,zero_lt_one,fun w h => (ne ⟨w,h⟩).elim⟩
  obtain ⟨ε,he,low⟩ := margin
  let B : Body n := ⟨closedBall a ε,convex_closedBall _ _,isCompact_closedBall _ _,⟨a,mem_closedBall_self he.le⟩⟩
  let P := hullPair K B
  have inc : (K : Set (Space n)) ∪ B ⊆ P := (subset_convexHull ℝ _).trans subset_closure
  have inB : (B : Set (Space n)) ⊆ P := subset_union_right.trans inc
  have full : ball a ε ⊆ interior (P : Set (Space n)) := interior_maximal (ball_subset_closedBall.trans inB) isOpen_ball
  refine ⟨P,subset_union_left.trans inc,⟨a,full (mem_ball_self he)⟩,
    gap.trans_le (le_support P (innerSL ℝ u.val) (inB (mem_closedBall_self he.le))),?_⟩
  intro w hw
  change h P w.val=h K w.val
  rw [h_hullPair,max_eq_left]
  apply (support_le B (innerSL ℝ w.val)).mpr
  intro z hz
  have h := real_inner_le_norm w.val (z-a)
  rw [inner_sub_right,mem_sphere_zero_iff_norm.mp w.property,one_mul] at h
  have dist : ‖z-a‖ ≤ ε := mem_closedBall_iff_norm.mp hz
  have bound := low w hw
  change ε ≤ sphereSupport K w-⟪w.val,a⟫ at bound
  change ⟪w.val,z⟫ ≤ sphereSupport K w
  linarith

theorem rank_of_no_chart_flat {n : ℕ} [NeZero n] (i : Fin (n+1)) (K : Body (n+1))
    (none : ∀ d ∈ symmetricFlatDirections (chartFunction i K) 0, d=0) :
    n ≤ finrank ℝ (affineSpan ℝ (K : Set (Space (n+1)))).direction := by
  let D := ball (0 : Space n) 1
  let L := dropCoordinate i
  let A := affineSpan ℝ (K : Set (Space (n+1)))
  let T := A.map L.toAffineMap
  have sub : euclideanSlopes (chartFunction i K) D ⊆ (T : Set (Space n)) := by
    rintro p ⟨x,_,hp⟩
    obtain ⟨z,hz,eq⟩ := (subgrad_chartFunction_iff i K x p).mp hp
    exact ⟨z,subset_affineSpan ℝ _ hz.1,eq⟩
  have gap := envelope_gap_at_no_flat (convexOn_chartFunction i K) zero_lt_one (mem_ball_self zero_lt_one) none
  have pos := positive_slope_volume_of_envelope_gap (convexOn_chartFunction i K) zero_lt_one
    (mem_ball_self zero_lt_one) gap
  have top : T = ⊤ := by
    by_contra ne
    exact pos.ne' (measure_mono_null sub (Measure.addHaar_affineSubspace volume T ne))
  have rank : finrank ℝ T.direction ≤ finrank ℝ A.direction := by
    dsimp only [T]
    rw [AffineSubspace.map_direction]
    exact Submodule.finrank_map_le _ _
  rw [top,AffineSubspace.direction_top,finrank_top,finrank_euclideanSpace_fin] at rank
  exact rank

/-- At a chart center with no affine direction, exclusion from a mixed area
support excludes that normal for every possible body in that slot. -/
theorem no_chart_flat_lifts_support {m : ℕ} (i : Fin (m+2)) (K L : Body (m+2))
    (C : Fin m → Body (m+2))
    (none : ∀ d ∈ symmetricFlatDirections (chartFunction i K) 0, d=0)
    (mem : gnomonic i 0 ∈ (mixedAreaMeasure (Fin.cons L C) : Measure _).support) :
    gnomonic i 0 ∈ (mixedAreaMeasure (Fin.cons K C) : Measure _).support := by
  let U := (mixedAreaMeasure (Fin.cons K C)).toMeasure.supportᶜ
  by_contra out
  have openU : IsOpen U := Measure.isClosed_support.isOpen_compl
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp (openU.preimage (continuous_gnomonic i)) 0 out
  obtain ⟨a,gap,ext⟩ := chart_cap_separating_point i K none hr
  have scaled : sphereSupport K (gnomonic i 0) < ⟪(gnomonic i 0).val,a⟫ := by
    change h K (‖chartVector i 0‖⁻¹ • chartVector i 0) < ⟪‖chartVector i 0‖⁻¹ • chartVector i 0,a⟫
    have inv := chartVector_inv_pos i 0
    rw [h_smul_normal K _ inv.le,real_inner_smul_left]
    exact mul_lt_mul_of_pos_left gap inv
  obtain ⟨P,inc,full,more,same⟩ := thicken_separating_point K openU scaled
    (fun w hw => ext w (fun h => hw (image_subset_iff.mpr sub h)))
  have eq := area_eq_of_enlargement_on_support C K P inc full (rank_of_no_chart_flat i K none)
    (fun _ hu => same (by simpa [U] using hu))
  exact more.ne ((enlargement_eq_on_every_support C K P inc eq L mem).symm)

end AFEquality.Extrusion
