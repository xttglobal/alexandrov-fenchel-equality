/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Continuity
import Mathlib.Topology.MetricSpace.Closeds

/-! Blaschke selection for the Hausdorff space of nonempty Euclidean compact convex bodies. -/

noncomputable section
namespace AFEquality
open Set Filter Metric TopologicalSpace
open scoped Topology
variable {n : ℕ}

private def packedBody (K : Body n) : NonemptyCompacts (Space n) := ⟨⟨K,K.isCompact⟩,K.nonempty⟩

private theorem closed_convex_compacts : IsClosed {H : NonemptyCompacts (Space n) | Convex ℝ (H : Set (Space n))} := by
  apply IsSeqClosed.isClosed
  intro F A hF hlim
  have approx (x : Space n) (hx : x ∈ A) :
      ∃ z : ℕ → Space n, (∀ j, z j ∈ F j) ∧ Tendsto z atTop (𝓝 x) := by
    choose z hz eq using fun j => (F j).isCompact.exists_infDist_eq_dist (F j).nonempty x
    refine ⟨z,hz,?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    have conv := (lipschitz_infDist_set x).continuous.continuousAt.tendsto.comp hlim
    have e : (fun j => dist (z j) x) = fun j => infDist x (F j) := funext fun j => (dist_comm ..).trans (eq j).symm
    simpa only [e,Function.comp_def,infDist_zero_of_mem hx] using conv
  intro x hx y hy a b ha hb sum
  obtain ⟨u,hu,cu⟩ := approx x hx
  obtain ⟨v,hv,cv⟩ := approx y hy
  let z := a • x + b • y
  let w := fun j => a • u j + b • v j
  have member (j) : w j ∈ F j := hF j (hu j) (hv j) ha hb sum
  have cw : Tendsto w atTop (𝓝 z) := (tendsto_const_nhds.smul cu).add (tendsto_const_nhds.smul cv)
  have cd : Tendsto (fun j => dist z (w j)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=z)).dist cw
  have cz : Tendsto (fun j => infDist z (F j)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => infDist_nonneg) (fun j => infDist_le_dist_of_mem (member j)) cd
  exact (A.isCompact.isClosed.mem_iff_infDist_zero A.nonempty).mpr
    (tendsto_nhds_unique ((lipschitz_infDist_set z).continuous.continuousAt.tendsto.comp hlim) cz)

private theorem closedEmbedding_packedBody : Topology.IsClosedEmbedding (packedBody (n:=n)) := by
  have isom : Isometry (packedBody (n:=n)) := Isometry.of_dist_eq fun _ _ => rfl
  refine ⟨isom.isEmbedding,?_⟩
  have range : Set.range (packedBody (n:=n)) = {H : NonemptyCompacts (Space n) | Convex ℝ (H : Set (Space n))} := by
    ext H
    constructor
    · rintro ⟨K,rfl⟩; exact K.convex
    · intro h
      exact ⟨⟨H,h,H.isCompact,H.nonempty⟩,SetLike.coe_injective rfl⟩
  exact range ▸ closed_convex_compacts

/-- Bodies contained in any fixed compact set form a compact family for Hausdorff convergence. -/
theorem isCompact_bodies_subset {S : Set (Space n)} (hs : IsCompact S) :
    IsCompact {K : Body n | (K : Set (Space n)) ⊆ S} :=
  closedEmbedding_packedBody.isCompact_preimage (NonemptyCompacts.isCompact_subsets_of_isCompact hs)

/-- Containing a given point is closed under Hausdorff limits. -/
theorem isClosed_bodies_containing (x : Space n) : IsClosed {K : Body n | x ∈ K} := by
  have e : {K : Body n | x ∈ K} = {K | infDist x (packedBody K) = 0} :=
    Set.ext fun K => K.isClosed.mem_iff_infDist_zero K.nonempty
  rw [e]
  exact isClosed_eq ((lipschitz_infDist_set x).continuous.comp closedEmbedding_packedBody.continuous) continuous_const

end AFEquality
