/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CriticalDegeneratePairs
import AFEquality.CriticalSupportSpan

/-! Intrinsic and complementary nondegeneracy of a critical block. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped InnerProductSpace

variable {k : ℕ}

/-- The reference tuple of a critical block remains critical in its intrinsic coordinates. -/
theorem intrinsic_block_critical (C : Fin k → Body (k+2)) (I : Finset (Fin k)) (hc : CriticalCollection C)
    (d : collectionRank C I = I.card+1) :
    CriticalCollection (orthogonalBody (collectionSpan C I) d ∘ C ∘ I.orderEmbOfFin rfl) := by
  let e := (I.orderEmbOfFin rfl).toEmbedding
  intro J hJ
  have hi : J.map e ⊆ I := by
    rintro _ hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    exact I.orderEmbOfFin_mem rfl i
  change J.card+1 ≤ collectionRank (linearImage (orthogonalCoordinates (collectionSpan C I) d) ∘ C ∘ e) J
  rw [collectionRank,collectionSpan_image_reindex,finrank_map_inside _ _ d (collectionSpan_mono C hi)]
  simpa only [Finset.card_map, collectionRank] using hc (J.map e) hJ.map

/-- Every remaining collection has sufficient rank after orthogonal projection along the block. -/
theorem complement_of_critical_block_essential (C : Fin k → Body (k+2)) (I : Finset (Fin k))
    (hc : CriticalCollection C) (d : collectionRank C I = I.card+1) :
    EssentialCollection (orthogonalBody (collectionSpan C I)ᗮ (critical_complement_dimension C I d) ∘ C ∘ Iᶜ.orderEmbOfFin rfl) := by
  let e := (Iᶜ.orderEmbOfFin rfl).toEmbedding
  intro J
  change J.card ≤ collectionRank (orthogonalBody (collectionSpan C I)ᗮ _ ∘ C ∘ e) J
  rw [projected_collection_rank]
  by_cases hn : J.Nonempty
  · have hbound := hc (I ∪ J.map e) (hn.map.mono Finset.subset_union_right)
    have hj : Disjoint I (J.map e) := by
      apply Finset.disjoint_left.mpr
      rintro _ hi ht
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp ht
      exact (Finset.mem_compl.mp (Iᶜ.orderEmbOfFin_mem rfl j)) hi
    have rank := Submodule.finrank_add_inf_finrank_orthogonal
      (collectionSpan_mono C (Finset.subset_union_left (s₁:=I) (s₂:=J.map e)))
    rw [Finset.card_union_of_disjoint hj, Finset.card_map] at hbound
    change collectionRank C I + _ = collectionRank C (I ∪ J.map e) at rank
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

/-- For any critical block the projected complementary factor against its ball is strictly positive
and the intrinsic mixed area measure spans the entire subspace of that block. -/
theorem critical_block_nondegeneracy (C : Fin k → Body (k+2)) (I : Finset (Fin k)) (hc : CriticalCollection C)
    (d : collectionRank C I = I.card+1) :
    let S := collectionSpan C I
    let c := critical_complement_dimension C I d
    let A := orthogonalBody S d ∘ C ∘ I.orderEmbOfFin rfl
    let D := orthogonalBody Sᗮ c ∘ C ∘ Iᶜ.orderEmbOfFin rfl
    0 < mixedVolume (Fin.cons (orthogonalBody Sᗮ c (ballBody _)) D) ∧
      Submodule.span ℝ (((↑) : Sphere (I.card+1) → Space (I.card+1)) ''
        (mixedAreaMeasure A : Measure (Sphere (I.card+1))).support) = ⊤ := by
  dsimp only
  rw [orthogonalBody_ball]
  refine ⟨(mixedVolume_pos_iff_essentialCollection _).mpr ?_,critical_area_support_spans _ (intrinsic_block_critical C I hc d)⟩
  apply (essentialCollection_cons_full_iff (le_refl _) _ _ _).mpr (complement_of_critical_block_essential C I hc d)
  exact ⟨0,(Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall)
    (Metric.mem_ball_self zero_lt_one)⟩

end AFEquality.SubspaceProduct
