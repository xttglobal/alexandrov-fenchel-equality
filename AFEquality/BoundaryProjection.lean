/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolytopeFormula
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! Metric projection and monotonicity of boundary Hausdorff measure. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology MeasureTheory
variable {n : ℕ}

def metricProjection (K : Body n) (x : Space n) : Space n :=
  (exists_norm_eq_iInf_of_complete_convex K.nonempty K.isCompact.isComplete K.convex x).choose

theorem metricProjection_mem (K : Body n) (x : Space n) : metricProjection K x ∈ K :=
  (exists_norm_eq_iInf_of_complete_convex K.nonempty K.isCompact.isComplete K.convex x).choose_spec.1

theorem metricProjection_normal (K : Body n) (x : Space n) {w : Space n} (hw : w ∈ K) :
    ⟪x-metricProjection K x,w-metricProjection K x⟫ ≤ 0 :=
  ((norm_eq_iInf_iff_real_inner_le_zero K.convex (metricProjection_mem K x)).mp
    (exists_norm_eq_iInf_of_complete_convex K.nonempty K.isCompact.isComplete K.convex x).choose_spec.2) w hw

private theorem projection_inner_bound {x y p q : Space n}
    (h₁ : ⟪x-p,q-p⟫ ≤ 0) (h₂ : ⟪y-q,p-q⟫ ≤ 0) :
    ‖p-q‖^2 ≤ ⟪x-y,p-q⟫ := by
  have h : 0 ≤ ⟪x-p,p-q⟫ := by
    rw [← neg_sub q p,inner_neg_right]
    linarith
  rw [show x-y = (x-p)+(p-q)-(y-q) by abel,inner_sub_left,inner_add_left,real_inner_self_eq_norm_sq]
  linarith

/-- Metric projection onto an arbitrary compact convex body is a contraction. -/
theorem lipschitz_metricProjection (K : Body n) : LipschitzWith 1 (metricProjection K) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let p := metricProjection K x
  let q := metricProjection K y
  have h := (projection_inner_bound (metricProjection_normal K x (metricProjection_mem K y))
    (metricProjection_normal K y (metricProjection_mem K x))).trans (real_inner_le_norm _ _)
  change ‖p-q‖^2 ≤ ‖x-y‖ * ‖p-q‖ at h
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  change ‖p-q‖ ≤ ‖x-y‖
  by_cases hz : ‖p-q‖ = 0
  · exact hz ▸ norm_nonneg _
  · exact le_of_mul_le_mul_right (by simpa only [sq] using h) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))

theorem metricProjection_of_exposed_ray (K : Body n) {p u : Space n} (hp : p ∈ exposedFace K u)
    {t : ℝ} (ht : 0 ≤ t) : metricProjection K (p+t • u) = p := by
  let z := p+t • u
  let q := metricProjection K z
  have hq : q ∈ K := metricProjection_mem K z
  have h : ⟪z-p,q-p⟫ ≤ 0 := by
    simp only [z,add_sub_cancel_left,real_inner_smul_left,inner_sub_right,hp.2]
    rw [← mul_sub]
    exact mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr (le_support K (innerSL ℝ u) hq))
  have hh := projection_inner_bound (metricProjection_normal K z hp.1) h
  simp only [sub_self,inner_zero_left] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (q-p)] : ‖q-p‖ = 0))

set_option maxHeartbeats 650000 in
theorem frontier_has_supporting_normal (K : Body n) {x : Space n} (hx : x ∈ frontier (K : Set (Space n))) :
    ∃ u : Space n, u ≠ 0 ∧ x ∈ exposedFace K u := by
  by_cases hi : (interior (K : Set (Space n))).Nonempty
  · exact exists_normal_of_mem_frontier hi hx
  let V := (affineSpan ℝ (K : Set (Space n))).direction
  have hxK : x ∈ K := by simpa [K.isClosed.closure_eq] using hx.1
  have hspan : affineSpan ℝ (K : Set (Space n)) ≠ ⊤ :=
    fun h => hi (K.convex.interior_nonempty_iff_affineSpan_eq_top.mpr h)
  have hn : ((affineSpan ℝ (K : Set (Space n))) : Set (Space n)).Nonempty :=
    K.nonempty.mono (subset_affineSpan ℝ (K : Set (Space n)))
  have hV : V ≠ ⊤ := fun h => hspan ((AffineSubspace.direction_eq_top_iff_of_nonempty hn).mp h)
  have horth : Vᗮ ≠ ⊥ := fun e => hV (Submodule.orthogonal_eq_bot_iff.mp e)
  obtain ⟨u,hu,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth
  refine ⟨u,hne,hxK,(le_support K (innerSL ℝ u) hxK).antisymm ((support_le _ _).mpr ?_)⟩
  intro y hy
  have hyx : y-x ∈ V := by
    change y-x ∈ (affineSpan ℝ (K : Set (Space n))).direction
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (s := (K : Set (Space n))) hy hxK
  have he := Submodule.inner_left_of_mem_orthogonal hyx hu
  rw [inner_sub_right,sub_eq_zero] at he
  exact he.le

private theorem exists_frontier_on_ray (K : Body n) {x u : Space n} (hx : x ∈ K) (hu : u ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ x+t • u ∈ frontier (K : Set _) := by
  let f (t : ℝ) := x+t • u
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  let a := (h K u-⟪u,x⟫)/‖u‖^2
  have hnorm : 0 < ‖u‖^2 := by positivity
  have bound (t : ℝ) (ht : f t ∈ K) : t ≤ a := by
    apply (le_div_iff₀ hnorm).mpr
    have he := le_support K (innerSL ℝ u) ht
    change ⟪u,x+t • u⟫ ≤ h K u at he
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at he
    linarith
  have ha : 0 ≤ a := bound 0 (by simpa [f] using hx)
  let S := Icc (0 : ℝ) (a+1) ∩ f ⁻¹' (K : Set _)
  have hc : IsCompact S := isCompact_Icc.inter_right (K.isClosed.preimage hf)
  have hn : S.Nonempty := ⟨0,⟨le_rfl,by linarith⟩,by simpa [f] using hx⟩
  obtain ⟨s,hs,hm⟩ := hc.exists_isMaxOn hn continuous_id.continuousOn
  have hh := bound s hs.2
  refine ⟨s,hs.1.1,subset_closure hs.2,?_⟩
  intro hi
  let U := f ⁻¹' interior (K : Set _) ∩ Iio (a+1)
  have mem : U ∈ 𝓝[>] s := nhdsWithin_le_nhds (((isOpen_interior.preimage hf).inter isOpen_Iio).mem_nhds
    ⟨hi,by exact lt_of_le_of_lt hh (lt_add_one a)⟩)
  obtain ⟨t,ht,hts⟩ := Filter.nonempty_of_mem (inter_mem mem (self_mem_nhdsWithin (s := Ioi s)))
  have hKt : f t ∈ (K : Set (Space n)) :=
    interior_subset (show f t ∈ interior (K : Set (Space n)) from ht.1)
  have htS : t ∈ S := ⟨⟨hs.1.1.trans hts.le,ht.2.le⟩,hKt⟩
  exact (show s < t from hts).not_ge (show t ≤ s from hm htS)

/-- Every boundary point of the smaller body is a metric projection of a boundary point
of the larger body. This also covers bodies with empty interior. -/
theorem frontier_subset_projection_frontier {K L : Body n} (hKL : K ≤ L) :
    frontier (K : Set _) ⊆ metricProjection K '' frontier (L : Set _) := by
  intro x hx
  obtain ⟨u,hu,hface⟩ := frontier_has_supporting_normal K hx
  obtain ⟨t,ht,hL⟩ := exists_frontier_on_ray L (hKL hface.1) hu
  exact ⟨x+t • u,hL,metricProjection_of_exposed_ray K hface ht⟩

/-- Monotonicity of boundary Hausdorff measure under inclusion of convex bodies,
valid for every nonnegative Hausdorff dimension parameter. -/
theorem boundary_hausdorff_mono {K L : Body n} (hKL : K ≤ L) {d : ℝ} (hd : 0 ≤ d) :
    μH[d] (frontier (K : Set (Space n))) ≤ μH[d] (frontier (L : Set (Space n))) := by
  apply (measure_mono (frontier_subset_projection_frontier hKL)).trans
  simpa using (lipschitz_metricProjection K).hausdorffMeasure_image_le hd (frontier (L : Set _))

end AFEquality
