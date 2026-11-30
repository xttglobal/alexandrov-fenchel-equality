/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MinkowskiFirst
import AFEquality.StrictMixedMonotonicity
import AFEquality.GenuineFacetRefinement
import AFEquality.PolytopeSupport
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue

/-! Circumscribed polytopes with normals from the original surface area
measure, as required for the block replacement. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory Metric Filter FacetMatrix
open scoped RealInnerProductSpace Topology
variable {m : ℕ}

abbrev diagonalSurfaceArea (K : Body (m+2)) := (mixedAreaMeasure (fun _ : Fin (m+1) => K)).toMeasure

/-- Surface area support determines the supporting halfspaces of a body
with nonempty interior, even when that support omits some directions. -/
theorem mem_of_area_support_bounds (K : Body (m+2)) (full : (interior (K : Set (Space (m+2)))).Nonempty)
    (x : Space (m+2)) (bounds : ∀ u ∈ (diagonalSurfaceArea K).support, ⟪u.val,x⟫ ≤ h K u.val) : x ∈ K := by
  let Q := hullPair K (pointBody x)
  let D := fun _ : Fin (m+1) => K
  let U : Set (Space (m+2)) := (K : Set (Space (m+2))) ∪ (pointBody x : Set (Space (m+2)))
  have intoHull : U ⊆ (Q : Set (Space (m+2))) := (subset_convexHull ℝ U).trans subset_closure
  have inc : (K : Set (Space (m+2))) ⊆ (Q : Set (Space (m+2))) := Set.Subset.trans Set.subset_union_left intoHull
  have xin : x ∈ Q := intoHull (Or.inr (show x ∈ pointBody x from rfl))
  have same : (∫ u, sphereSupport Q u ∂(diagonalSurfaceArea K)) = ∫ u, sphereSupport K u ∂(diagonalSurfaceArea K) := by
    apply integral_congr_ae
    filter_upwards [Measure.support_mem_ae (μ:=diagonalSurfaceArea K)] with u hu
    change h (hullPair K (pointBody x)) u.val = h K u.val
    rw [h_hullPair,h_point,max_eq_left (bounds u hu)]
  have pair : mixedVolume (Fin.cons Q D) = bodyVolume K := by
    change (∫ u, sphereSupport Q u ∂(mixedAreaMeasure D)) = ∫ u, sphereSupport K u ∂(mixedAreaMeasure D) at same
    rw [(mixedAreaMeasure_represents D).2 Q,(mixedAreaMeasure_represents D).2 K] at same
    have id : Fin.cons K D = fun _ : Fin (m+2) => K := by
      funext i; exact Fin.cases rfl (fun _ => rfl) i
    rw [id,mixedVolume_self] at same
    exact (mul_right_inj' (by positivity : ((m+2:ℕ):ℝ) ≠ 0)).mp same
  have pos : 0 < bodyVolume K := ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior volume full).ne' K.isCompact.measure_ne_top
  have mv := minkowski_first_inequality Q K
  change bodyVolume Q * bodyVolume K ^ (m+1) ≤ mixedVolume (Fin.cons Q D) ^ (m+2) at mv
  rw [pair,pow_succ (bodyVolume K) (m+1),mul_comm (bodyVolume K^(m+1))] at mv
  have vol : bodyVolume Q ≤ bodyVolume K := (mul_le_mul_iff_left₀ (pow_pos pos (m+1))).mp mv
  by_contra out
  exact vol.not_gt (bodyVolume_lt_of_proper_inclusion inc (full.mono (interior_mono inc)) (fun h => out (h xin)))

set_option maxHeartbeats 1200000 in
private theorem finite_area_test (K : Body (m+2)) (full : (interior (K : Set (Space (m+2)))).Nonempty)
    (ε : ℝ) (ep : 0 < ε) :
    ∃ I : Finset (diagonalSurfaceArea K).support, ∀ x : Space (m+2),
      (∀ u ∈ I, ⟪u.val.val,x⟫ ≤ h K u.val.val) → infDist x (K : Set _) ≤ ε := by
  classical
  let L := {x : Space (m+2) | infDist x (K : Set _) = ε}
  have near {x : Space (m+2)} (hx : infDist x (K : Set _) ≤ ε) : x ∈ cthickening ε (K : Set _) := by
    obtain ⟨z,hz,eq⟩ := K.isCompact.exists_infDist_eq_dist K.nonempty x
    exact mem_cthickening_of_dist_le x z ε _ hz (eq ▸ hx)
  have compact : IsCompact L := K.isCompact.cthickening.of_isClosed_subset
    (isClosed_eq (continuous_infDist_pt _) continuous_const) (fun x hx => near (le_of_eq hx))
  let U (u : (diagonalSurfaceArea K).support) := {x : Space (m+2) | h K u.val.val < ⟪u.val.val,x⟫}
  have openU u : IsOpen (U u) := isOpen_lt continuous_const (innerSL ℝ u.val.val).continuous
  have cover : L ⊆ ⋃ u, U u := by
    intro x hx
    by_contra notin
    have inK := mem_of_area_support_bounds K full x (fun u hu => le_of_not_gt
      (fun e => notin (mem_iUnion.mpr ⟨⟨u,hu⟩,e⟩)))
    have eq : infDist x (K : Set _) = ε := hx
    exact ep.ne' ((infDist_zero_of_mem inK).symm.trans eq).symm
  obtain ⟨I,hit⟩ := compact.elim_finite_subcover U openU cover
  refine ⟨I,fun x hx => ?_⟩
  let W := supportRegion (fun u : I => u.val.val.val) (fun u => h K u.val.val.val)
  have inc : (K : Set _) ⊆ W := fun y hy u => le_support K (innerSL ℝ u.val.val.val) hy
  obtain ⟨z,hz⟩ := K.nonempty
  by_contra! far
  have path := (convex_supportRegion _ (fun u : I => h K u.val.val.val)).isPreconnected.intermediate_value
    (inc hz) (show x ∈ W from fun u => hx u.val u.property) (continuous_infDist_pt (K : Set _)).continuousOn
  obtain ⟨y,hy,on⟩ := path (show ε ∈ Icc (infDist z (K : Set _)) (infDist x (K : Set _)) from
    ⟨(infDist_zero_of_mem hz).trans_le ep.le,far.le⟩)
  obtain ⟨u,hu,vu⟩ := mem_iUnion₂.mp (hit (show y ∈ L from on))
  exact (hy ⟨u,hu⟩).not_gt vu

/-- A decreasing sequence of outer polytopes tends to the original centered
full-dimensional body in Hausdorff distance. Every facet normal of every
approximant belongs to the support of the original surface area measure. -/
theorem exists_circumscribed_block_polytopes (K : Body (m+2))
    (center : (0 : Space (m+2)) ∈ interior (K : Set _)) :
    ∃ Q : ℕ → Body (m+2), Tendsto Q atTop (𝓝 K) ∧
      (∀ j : ℕ, (Q (j+1) : Set (Space (m+2))) ⊆ (Q j : Set (Space (m+2)))) ∧
      ∀ j : ℕ, IsPolytope (Q j) ∧ (0 : Space (m+2)) ∈ interior (Q j : Set _) ∧
        ((K : Set (Space (m+2))) ⊆ (Q j : Set (Space (m+2)))) ∧ (diagonalSurfaceArea (Q j)).support ⊆ (diagonalSurfaceArea K).support := by
  classical
  let ε (j : ℕ) := 1/((j:ℝ)+1)
  have ep (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  choose T test using fun j => finite_area_test K ⟨0,center⟩ (ε j) (ep j)
  let I (j : ℕ) := (Finset.range (j+1)).biUnion T
  have incl (j) : T j ⊆ I j := fun _ h => Finset.mem_biUnion.mpr ⟨j,by simp,h⟩
  have grow (j : ℕ) : I j ⊆ I (j+1) := Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (by omega))
  let u (j : ℕ) (a : I j) := a.val.val
  let N (j : ℕ) := supportRegion (fun a => (u j a).val) (fun a => h K (u j a).val)
  have within j (x) (hx : x ∈ N j) : infDist x (K : Set _) ≤ ε j :=
    test j x (fun v hv => hx ⟨v,incl j hv⟩)
  have contain j : (K : Set _) ⊆ N j := fun x hx a => le_support K (innerSL ℝ (u j a).val) hx
  have compact j : IsCompact (N j) := by
    apply (K.isCompact.cthickening (r:=ε j)).of_isClosed_subset (supportRegion_isClosed _ _)
    intro x hx
    obtain ⟨y,hy,eq⟩ := K.isCompact.exists_infDist_eq_dist K.nonempty x
    exact mem_cthickening_of_dist_le _ _ _ _ hy (eq ▸ within j x hx)
  let Q j : Body (m+2) := ⟨N j,convex_supportRegion _ _,compact j,K.nonempty.mono (contain j)⟩
  have distance j : dist (Q j) K ≤ ε j := by
    apply hausdorffDist_le_of_mem_dist (ep j).le
    · intro x hx
      obtain ⟨y,hy,eq⟩ := K.isCompact.exists_infDist_eq_dist K.nonempty x
      exact ⟨y,hy,eq ▸ within j x hx⟩
    · intro x hx
      exact ⟨x,contain j hx,by simpa using (ep j).le⟩
  refine ⟨Q,tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) distance
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))),?_,?_⟩
  · intro j x hx a
    exact hx ⟨a.val,grow j a.property⟩
  intro j
  have pr : (Q j : Set _) = supportRegion (fun a => (u j a).val) (fun a => h K (u j a).val) := rfl
  have poly := isPolytope_of_supportRegion (Q j) _ _ pr
  have full := interior_mono (contain j) center
  refine ⟨poly,full,contain j,?_⟩
  intro z hz
  let D := fun _ : Fin (m+1) => Q j
  obtain ⟨ν,area,hs⟩ := polytopal_area_support D (fun _ => poly)
  change z ∈ (mixedAreaMeasure D).toMeasure.support at hz
  rw [(mixedAreaMeasure_represents D).unique area,hs] at hz
  change 0 < mixedVolume (fun _ : Fin (m+1) => projectedFace (Q j) z) at hz
  rw [mixedVolume_self,projectedFace_volume] at hz
  obtain ⟨a,eq,_⟩ := positive_facet_normal_in_range (Q j) (u j) _ pr full z hz.ne'
  exact eq ▸ a.val.property

end AFEquality
