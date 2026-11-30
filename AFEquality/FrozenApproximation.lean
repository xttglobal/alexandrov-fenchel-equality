/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Approximation
import AFEquality.CriticalCollections
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Nested inscribed polytopes preserving the affine hull and every polytopal slot. -/

noncomputable section
namespace AFEquality
open Set Filter Metric
open scoped Topology
variable {n k : ℕ}

/-- A compact convex body is the Hausdorff limit of increasing inscribed
polytopes with the same affine hull. A polytopal input gives a constant sequence. -/
theorem exists_nested_inscribed_polytopes (K : Body n) :
    ∃ P : ℕ → Body n, (∀ j, IsPolytope (P j)) ∧
      (∀ j, (P j : Set (Space n)) ⊆ K) ∧
      (∀ i j, i ≤ j → (P i : Set (Space n)) ⊆ P j) ∧
      (∀ j, affineSpan ℝ (P j : Set (Space n)) = affineSpan ℝ (K : Set (Space n))) ∧
      (IsPolytope K → ∀ j, P j = K) ∧ Tendsto P atTop (𝓝 K) := by
  classical
  by_cases pol : IsPolytope K
  · exact ⟨fun _ => K,fun _ => pol,fun _ => Subset.rfl,fun _ _ _ => Subset.rfl,
      fun _ => rfl,fun _ _ => rfl,tendsto_const_nhds⟩
  let e (j : ℕ) : ℝ := 1/(j+1:ℝ)
  have ep (j) : 0 < e j := by dsimp [e]; positivity
  choose F sub fin cover using fun j : ℕ =>
    finite_approx_of_totallyBounded K.isCompact.totallyBounded (e j) (ep j)
  obtain ⟨T,tk,span,ind⟩ := exists_affineIndependent ℝ (Space n) (K : Set (Space n))
  have tf := finite_set_of_fin_dim_affineIndependent ℝ ind
  let G (i : ℕ) := T ∪ ⋃ j ∈ Finset.range (i+1), F j
  have finite (i) : (G i).Finite := tf.union ((Finset.range (i+1)).finite_toSet.biUnion (fun j _ => fin j))
  have within (i) : G i ⊆ K := union_subset tk (iUnion₂_subset fun j _ => sub j)
  have net (i) : F i ⊆ G i := fun x hx => Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_self _),hx⟩)
  have close (i) (x : Space n) (hx : x ∈ K) : ∃ y ∈ F i, dist x y < e i := by
    simpa only [mem_iUnion,exists_prop,mem_ball] using cover i hx
  obtain ⟨x,hx⟩ := K.nonempty
  have ne (i) : (G i).Nonempty := by
    obtain ⟨y,hy,_⟩ := close i x hx
    exact ⟨y,net i hy⟩
  let P (i : ℕ) : Body n := ⟨convexHull ℝ (G i),convex_convexHull _ _,
    (finite i).isCompact_convexHull ℝ,convexHull_nonempty_iff.mpr (ne i)⟩
  have inside (i) : (P i : Set (Space n)) ⊆ K := convexHull_min (within i) K.convex
  refine ⟨P,fun i => ⟨G i,finite i,rfl⟩,inside,?_,?_,fun h => (pol h).elim,?_⟩
  · intro i j le
    apply convexHull_mono
    apply union_subset_union_right
    apply iUnion₂_subset
    intro l hl
    exact fun x hx => mem_iUnion₂.mpr ⟨l,Finset.mem_range.mpr ((Finset.mem_range.mp hl).trans_le (by omega)),hx⟩
  · intro i
    apply le_antisymm (affineSpan_mono ℝ (inside i))
    rw [←span]
    exact affineSpan_mono ℝ ((show T ⊆ G i from subset_union_left).trans (subset_convexHull ℝ _))
  · apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro i
    rw [dist_comm]
    apply hausdorffDist_le_of_mem_dist (ep i).le
    · intro z hz
      obtain ⟨y,hy,h⟩ := close i z hz
      exact ⟨y,subset_convexHull ℝ _ (net i hy),h.le⟩
    · intro z hz
      exact ⟨z,inside i hz,(dist_self z).le.trans (ep i).le⟩

/-- Every stage has exactly the original rank function. Polytopal entries,
in particular the prescribed entries of all maximal critical blocks, are fixed. -/
theorem exists_frozen_polytopal_sequence (C : Fin k → Body n) :
    ∃ Y : ℕ → Fin k → Body n, (∀ i j, IsPolytope (Y i j)) ∧
      (∀ i l, i ≤ l → ∀ j, (Y i j : Set (Space n)) ⊆ Y l j) ∧
      (∀ i j, (Y i j : Set (Space n)) ⊆ C j) ∧
      (∀ i I, collectionSpan (Y i) I = collectionSpan C I) ∧
      (∀ j, IsPolytope (C j) → ∀ i, Y i j = C j) ∧ Tendsto Y atTop (𝓝 C) := by
  choose P pol sub nest span fixed lim using fun j => exists_nested_inscribed_polytopes (C j)
  refine ⟨fun i j => P j i,fun i j => pol j i,fun i l h j => nest j i l h,fun i j => sub j i,
    fun i I => ?_,fixed,tendsto_pi_nhds.mpr lim⟩
  unfold collectionSpan
  simp only [span]

end AFEquality
