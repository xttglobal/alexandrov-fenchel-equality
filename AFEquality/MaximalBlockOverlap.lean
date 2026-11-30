/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CriticalBlockGeometry
import AFEquality.SubcriticalReduction

/-! The complementary support and positive cross-pairings of a maximal critical set. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped NNReal RealInnerProductSpace
variable {k : ℕ}

theorem maximal_union_strict {n : ℕ} {C : Fin k → Body n} (hc : CriticalCollection C)
    {I : Finset (Fin k)} (hI : MaximalCriticalSet C I) (J : Finset (Fin k))
    (ne : J.Nonempty) (dis : Disjoint I J) : I.card+J.card+2 ≤ collectionRank C (I∪J) := by
  have lo := hc (I∪J) (hI.1.mono Finset.subset_union_left)
  have strict : collectionRank C (I∪J) ≠ (I∪J).card+1 := by
    intro eq
    have equal := hI.2.2 _ Finset.subset_union_left eq
    obtain ⟨j,hj⟩ := ne
    exact Finset.disjoint_left.mp dis (equal ▸ (Finset.mem_union_right I hj)) hj
  rw [Finset.card_union_of_disjoint dis] at lo strict
  omega

/-- Distinct maximal critical sets have linearly disjoint direction spaces. -/
theorem maximal_block_spaces_disjoint {n : ℕ} {C : Fin k → Body n} (hc : CriticalCollection C)
    {I J : Finset (Fin k)} (hI : MaximalCriticalSet C I) (hJ : MaximalCriticalSet C J) (ne : I ≠ J) :
    Disjoint (collectionSpan C I) (collectionSpan C J) := by
  have lo := maximal_union_strict hc hI J hJ.1 (maximalCriticalSets_disjoint hc hI hJ ne)
  have dimension := Submodule.finrank_sup_add_finrank_inf_eq (collectionSpan C I) (collectionSpan C J)
  rw [← collectionSpan_union] at dimension
  change collectionRank C (I∪J) + _ = collectionRank C I + collectionRank C J at dimension
  rw [hI.2.1,hJ.2.1] at dimension
  exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega))

/-- Removing a maximal critical set leaves a critical, codimension-one reference
family in its orthogonal complement. -/
theorem complement_of_maximal_block_critical (C : Fin k → Body (k+2))
    (hc : CriticalCollection C) (I : Finset (Fin k)) (hI : MaximalCriticalSet C I) :
    CriticalCollection (orthogonalBody (collectionSpan C I)ᗮ (critical_complement_dimension C I hI.2.1) ∘
      C ∘ Iᶜ.orderEmbOfFin rfl) := by
  let e := (Iᶜ.orderEmbOfFin rfl).toEmbedding
  intro J ne
  change J.card+1 ≤ collectionRank (orthogonalBody (collectionSpan C I)ᗮ _ ∘ C ∘ e) J
  rw [projected_collection_rank]
  have dis : Disjoint I (J.map e) := by
    apply Finset.disjoint_left.mpr
    rintro _ hi hj
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_compl.mp (Iᶜ.orderEmbOfFin_mem rfl x) hi
  have lo := maximal_union_strict hc hI (J.map e) ne.map dis
  rw [Finset.card_map] at lo
  have dim := Submodule.finrank_add_inf_finrank_orthogonal
    (collectionSpan_mono C (Finset.subset_union_left (s₁:=I) (s₂:=J.map e)))
  change collectionRank C I + _ = collectionRank C (I ∪ J.map e) at dim
  rw [hI.2.1] at dim
  omega

/-- Any test with at least one direction outside the block has a strictly
positive pairing with the projected complementary references. -/
theorem maximal_complement_positive (C : Fin k → Body (k+2)) (hc : CriticalCollection C)
    (I : Finset (Fin k)) (hI : MaximalCriticalSet C I) (K : Body (k+2))
    (out : ¬ (affineSpan ℝ (K : Set (Space (k+2)))).direction ≤ collectionSpan C I) :
    let S := collectionSpan C I
    let π := orthogonalBody Sᗮ (critical_complement_dimension C I hI.2.1)
    0 < mixedVolume (Fin.cons (π K) (π ∘ C ∘ Iᶜ.orderEmbOfFin rfl)) := by
  let S := collectionSpan C I
  let c := critical_complement_dimension C I hI.2.1
  let L := orthogonalCoordinates Sᗮ c
  apply (mixedVolume_pos_iff_essentialCollection _).mpr
  apply essential_cons_of_critical _ (complement_of_maximal_block_critical C hc I hI)
  obtain ⟨x,hx,ne⟩ := SetLike.not_le_iff_exists.mp out
  have val : L x ≠ 0 := by
    intro eq
    have proj : Sᗮ.orthogonalProjectionOnto x = 0 := by
      exact (((stdOrthonormalBasis ℝ Sᗮ).reindex (finCongr c)).repr.map_eq_zero_iff).mp eq
    have mem := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp proj
    exact ne (by simpa only [Submodule.orthogonal_orthogonal] using mem)
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  have mem : L x ∈ (affineSpan ℝ (linearImage L K : Set (Space (Iᶜ.card+1)))).direction := by
    rw [direction_affineSpan] at hx ⊢
    change L x ∈ vectorSpan ℝ (L.toAffineMap '' (K : Set _))
    rw [← L.toAffineMap.map_vectorSpan]
    exact ⟨x,hx,rfl⟩
  exact ⟨⟨L x,mem⟩,fun eq => val (congrArg Subtype.val eq)⟩

/-- Shenfeld–van Handel Lemma 11.8. The sum of the bodies of any other
maximal block is an admissible positive complementary test. -/
theorem other_maximal_block_positive (C : Fin k → Body (k+2)) (hc : CriticalCollection C)
    (I J : Finset (Fin k)) (hI : MaximalCriticalSet C I) (hJ : MaximalCriticalSet C J) (ne : I ≠ J) :
    let π := orthogonalBody (collectionSpan C I)ᗮ (critical_complement_dimension C I hI.2.1)
    0 < mixedVolume (Fin.cons (π (∑ j ∈ J, C j)) (π ∘ C ∘ Iᶜ.orderEmbOfFin rfl)) := by
  apply maximal_complement_positive C hc I hI
  rw [direction_affineSpan,← collectionSpan_eq_sum_direction]
  intro le
  have dis := (maximal_block_spaces_disjoint hc hI hJ ne).symm
  have bot : collectionSpan C J = ⊥ := by rwa [disjoint_iff,inf_eq_left.mpr le] at dis
  have dim := hJ.2.1
  change Module.finrank ℝ (collectionSpan C J) = J.card+1 at dim
  rw [bot,finrank_bot] at dim
  omega

end AFEquality.SubspaceProduct
