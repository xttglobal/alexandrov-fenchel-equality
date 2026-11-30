/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FacetDeletion
import AFEquality.PolytopeSupport
import AFEquality.DeficientSupport
import Mathlib.Analysis.Convex.Intrinsic

/-! The geometric inputs from a one-vertex deletion. -/

noncomputable section
open Set Metric MeasureTheory
open scoped Topology RealInnerProductSpace
namespace AFEquality

/-- At all normals outside the deleted vertex cone, at least one maximizing
vertex survives in the intermediate polytope. -/
theorem support_eq_after_vertex_deletion {n : ℕ} (X Z : Body n)
    (poly : IsPolytope X) (p u : Space n) (sub : (Z : Set (Space n)) ⊆ (X : Set (Space n)))
    (survive : ∀ x ∈ (X : Set (Space n)).extremePoints ℝ, x ≠ p → x ∈ Z)
    (outside : exposedFace X u ≠ {p}) : h Z u = h X u := by
  apply support_eq_of_surviving_maximizer sub
  by_contra none
  let V := (X : Set (Space n)).extremePoints ℝ
  obtain ⟨G,finiteG,hG⟩ := poly
  have finite : V.Finite := finiteG.subset (fun x hx => by
    change x ∈ (X : Set (Space n)).extremePoints ℝ at hx
    rw [hG] at hx
    exact extremePoints_convexHull_subset hx)
  have hull : (X : Set (Space n)) = convexHull ℝ V :=
    (closure_convexHull_extremePoints X.isCompact X.convex).symm.trans
      (finite.isCompact_convexHull ℝ).isClosed.closure_eq
  have only : V ∩ exposedFace X u ⊆ {p} := by
    intro x hx
    by_contra hp
    exact none ⟨x,hx.2,survive x hx.1 hp⟩
  apply outside
  apply eq_singleton_iff_nonempty_unique_mem.mpr
  refine ⟨exposedFace_nonempty X u,?_⟩
  have subset : exposedFace X u ⊆ {p} := by
    rw [exposedFace_eq_convexHull_generators finite hull u]
    exact convexHull_min only (convex_singleton _)
  exact fun x hx => subset hx

/-- A proper exposed face of a convex body containing zero in its relative
interior has strictly positive support number, including in a proper affine
subspace. -/
theorem support_pos_of_relint_proper_face {n : ℕ} (X : Body n) (u : Space n)
    (center : (0 : Space n) ∈ intrinsicInterior ℝ (X : Set (Space n)))
    (proper : exposedFace X u ≠ (X : Set (Space n))) : 0 < h X u := by
  have h0 : (0 : Space n) ∈ X := intrinsicInterior_subset center
  have hn : 0 ≤ h X u := by simpa only [h,map_zero] using le_support X (innerSL ℝ u) h0
  by_contra! neg
  have zero := le_antisymm neg hn
  apply proper
  apply Set.Subset.antisymm (fun _ h => h.1)
  intro y hy
  refine ⟨hy, le_antisymm (le_support X (innerSL ℝ u) hy) ?_⟩
  obtain ⟨o,ho,val_o⟩ := mem_intrinsicInterior.mp center
  let S := affineSpan ℝ (X : Set (Space n))
  let path (t : ℝ) : S := ⟨t • y,by
    simpa using S.smul_vsub_vadd_mem t (subset_affineSpan ℝ _ hy)
      (subset_affineSpan ℝ _ h0) (subset_affineSpan ℝ _ h0)⟩
  have path0 : path 0 = o := Subtype.ext (by simp [path,val_o])
  have cont : Continuous path :=
    (continuous_id.smul (continuous_const (y := y))).subtype_mk _
  have openNear := (cont.tendsto 0).eventually (isOpen_interior.mem_nhds (path0 ▸ ho))
  obtain ⟨t,ht,inside⟩ := (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0)
    (openNear.filter_mono nhdsWithin_le_nhds)).exists
  have at_t : path t ∈ (Subtype.val ⁻¹' (X : Set (Space n)) : Set S) := interior_subset inside
  change t • y ∈ X at at_t
  have le := le_support X (innerSL ℝ u) at_t
  change ⟪u,t • y⟫ ≤ h X u at le
  rw [real_inner_smul_right,zero] at le
  rw [zero]
  exact nonneg_of_mul_nonpos_right le ht

/-- If a reference body exposes just the deleted vertex, the mixed face
volume vanishes in that direction, in every dimension and with arbitrary
other polytopal references. The canonical area measure gives its whole
complementary open neighbourhood zero mass. -/
theorem deleted_vertex_not_mem_mixedArea_support {m : ℕ}
    (C : Fin (m+1) → Body (m+2)) (hc : ∀ i, IsPolytope (C i))
    (k : Fin (m+1)) (u : Sphere (m+2)) (p : Space (m+2))
    (vertex : exposedFace (C k) u.val = {p}) :
    u ∉ ((mixedAreaMeasure C : Measure (Sphere (m+2))).support) := by
  have pt : projectedFace (C k) u = pointBody (tangentCoordinates u p) := by
    apply SetLike.coe_injective
    rw [coe_projectedFace_eq_image_tangentCoordinates,vertex,Set.image_singleton]
    rfl
  have weight := mixedVolume_point (Ks := fun i => projectedFace (C i) u) k _ pt
  obtain ⟨μ,area,supp⟩ := polytopal_area_support C hc
  rw [(mixedAreaMeasure_represents C).unique area,supp]
  change ¬ 0 < mixedVolume (fun i => projectedFace (C i) u)
  simp [weight]

/-- A critical tuple has enough directions to use any one of its slots
twice. The extra index can increase the size of a subfamily by at most one
while preserving its span. -/
theorem essential_duplicate_of_critical {k n : ℕ} (C : Fin k → Body n)
    (critical : CriticalCollection C) (j : Fin k) : EssentialCollection (Fin.cons (C j) C) := by
  classical
  let f : Fin (k+1) → Fin k := Fin.cases j id
  have family : Fin.cons (C j) C = C ∘ f := by
    funext i
    refine Fin.cases ?_ (fun l => ?_) i <;> rfl
  intro I
  obtain empty | nonempty := I.eq_empty_or_nonempty
  · simp [empty,collectionRank_empty]
  have spanEq : collectionSpan (C ∘ f) I = collectionSpan C (I.image f) := by
    unfold collectionSpan
    rw [Finset.sup_image]
    rfl
  have rankEq := congrArg (fun S : Submodule ℝ (Space n) => Module.finrank ℝ S) spanEq
  change collectionRank (C ∘ f) I = collectionRank C (I.image f) at rankEq
  rw [family,rankEq]
  apply le_trans _ (critical _ (nonempty.image f))
  let J := I.erase 0
  have inj : Set.InjOn f (J : Set (Fin (k+1))) := by
    intro x hx y hy e
    obtain ⟨a,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Finset.ne_of_mem_erase hx)
    obtain ⟨b,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Finset.ne_of_mem_erase hy)
    exact congrArg Fin.succ (show a = b from e)
  have small : J.card ≤ (I.image f).card :=
    (Finset.card_image_of_injOn inj).symm.le.trans
      (Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset 0 I)))
  by_cases h0 : 0 ∈ I
  · have count : J.card+1 = I.card := Finset.card_erase_add_one h0
    omega
  · have eq : J = I := Finset.erase_eq_of_notMem h0
    rw [eq] at small
    omega

/-- The strictly positive mixed pairing of a vertex deletion, with the repeated
slot and the frame body in the canonical polarization of Euclidean volume. -/
theorem deletion_test_pair_positive {k : ℕ} (C : Fin k → Body (k+2))
    (critical : CriticalCollection C) (j : Fin k) (R : Body (k+2))
    (full : (interior (R : Set (Space (k+2)))).Nonempty) :
    0 < afVolume R (C j) C := by
  apply (mixedVolume_pos_iff_essentialCollection _).mpr
  apply (essentialCollection_cons_full_iff (le_refl _) R full _).mpr
  exact essential_duplicate_of_critical C critical j

end AFEquality
