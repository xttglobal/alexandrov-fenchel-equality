/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ProjectedBlockLifts
import AFEquality.SignedCriticalBlocks

/-! Indexing lower maximal critical blocks by the nonempty traces of the
original maximal blocks. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set FacetMatrix.SimpleFacetChart
variable {k n : ℕ}

def projectedTail (D : Fin k → Body (n+1)) (u : Sphere (n+1)) (j : Fin k) : Body n :=
  linearImage (tangentCoordinates u) (D j)

abbrev SurvivingBlocks (H : Body (k+3)) (D : Fin k → Body (k+3)) :=
  {I : BlockIndex (Fin.cons H D) // (dropHeadIndices I.val).Nonempty}

theorem maximal_block_eq_of_trace (H : Body (k+3)) (D : Fin k → Body (k+3)) (hc : CriticalCollection (Fin.cons H D))
    (I J : BlockIndex (Fin.cons H D)) (ne : (dropHeadIndices I.val).Nonempty) (eq : dropHeadIndices I.val=dropHeadIndices J.val) : I=J := by
  by_contra diff
  obtain ⟨z,hz⟩ := ne
  exact Finset.disjoint_left.mp (maximalCriticalSets_disjoint hc I.property J.property (fun e => diff (Subtype.ext e)))
    (mem_dropHeadIndices.mp hz) (mem_dropHeadIndices.mp (eq ▸ hz))

def blockTraceEquiv (H : Body (k+3)) (D : Fin k → Body (k+3)) (hc : CriticalCollection (Fin.cons H D))
    (u : Sphere (k+3)) (hu : u.val ∈ (affineSpan ℝ (H : Set (Space (k+3)))).direction) (good : GenericForTail H D u.val) :
    SurvivingBlocks H D ≃ BlockIndex (projectedTail D u) := by
  let toLower := fun I : SurvivingBlocks H D => (⟨dropHeadIndices I.val.val,
    (hc.maximal_projected_iff u hu good _).mpr ⟨I.property,I.val.val,I.val.property,rfl⟩⟩ : BlockIndex (projectedTail D u))
  refine Equiv.ofBijective toLower ⟨fun I J eq => Subtype.ext (maximal_block_eq_of_trace H D hc _ _ I.property
    (congrArg Subtype.val eq)),?_⟩
  intro J
  obtain ⟨non,K,max,eq⟩ := (hc.maximal_projected_iff u hu good _).mp J.property
  exact ⟨⟨⟨K,max⟩,eq.symm ▸ non⟩,Subtype.ext eq⟩

@[simp] theorem traceEquiv_block (H : Body (k+3)) (D : Fin k → Body (k+3)) (hc : CriticalCollection (Fin.cons H D))
    (u : Sphere (k+3)) (hu : u.val ∈ (affineSpan ℝ (H : Set (Space (k+3)))).direction) (good : GenericForTail H D u.val)
    (I : SurvivingBlocks H D) : ((blockTraceEquiv H D hc u hu good) I).val=dropHeadIndices I.val.val := rfl

theorem block_of_missing_head (I : Finset (Fin (k+1))) (miss : 0 ∉ I) :
    I=(dropHeadIndices I).map (Fin.succEmb k) := by
  ext i
  cases i using Fin.cases <;> simp [dropHeadIndices,miss]

theorem block_of_present_head (I : Finset (Fin (k+1))) (head : 0 ∈ I) :
    I=insert 0 ((dropHeadIndices I).map (Fin.succEmb k)) := by
  ext i
  cases i using Fin.cases <;> simp [dropHeadIndices,head]

theorem other_block_missing_head {H : Body (k+3)} {D : Fin k → Body (k+3)} (hc : CriticalCollection (Fin.cons H D))
    (G I : BlockIndex (Fin.cons H D)) (head : 0 ∈ G.val) (ne : I≠G) : 0 ∉ I.val :=
  fun mem => Finset.disjoint_left.mp (maximalCriticalSets_disjoint hc I.property G.property (fun e => ne (Subtype.ext e))) mem head

theorem other_block_survives {H : Body (k+3)} {D : Fin k → Body (k+3)} (hc : CriticalCollection (Fin.cons H D))
    (G I : BlockIndex (Fin.cons H D)) (head : 0 ∈ G.val) (ne : I≠G) : (dropHeadIndices I.val).Nonempty := by
  have m := block_of_missing_head I.val (other_block_missing_head hc G I head ne)
  have ne := I.property.1
  rw [m,Finset.map_nonempty] at ne
  exact ne

theorem off_block_span {H : Body (k+3)} {D : Fin k → Body (k+3)} (I : BlockIndex (Fin.cons H D)) (miss : 0 ∉ I.val) :
    collectionSpan (Fin.cons H D) I.val=collectionSpan D (dropHeadIndices I.val) := by
  conv_lhs => rw [block_of_missing_head I.val miss,collectionSpan_cons_tail]

set_option maxHeartbeats 800000 in
theorem projected_head_span {H : Body (k+3)} {D : Fin k → Body (k+3)} (hc : CriticalCollection (Fin.cons H D))
    (u : Sphere (k+3)) (hu : u.val ∈ (affineSpan ℝ (H : Set (Space (k+3)))).direction) (good : GenericForTail H D u.val)
    (I : SurvivingBlocks H D) (head : 0 ∈ I.val.val) :
    (collectionSpan (Fin.cons H D) I.val.val).map (tangentCoordinates u) =
      collectionSpan (projectedTail D u) (dropHeadIndices I.val.val) := by
  let J := (blockTraceEquiv H D hc u hu good) I
  let K := I.val.val
  let S := collectionSpan (Fin.cons H D) K
  have sub : collectionSpan D (dropHeadIndices K) ≤ S := by
    rw [← collectionSpan_cons_tail H D]
    apply collectionSpan_mono
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hx
    exact mem_dropHeadIndices.mp hj
  let C : Fin (k+1) → Body (k+3) := Fin.cons H D
  have slot (i) (hi : i ∈ K) : (affineSpan ℝ (C i : Set (Space (k+3)))).direction ≤ S :=
    Finset.le_sup (f:=fun i => (affineSpan ℝ (C i : Set (Space (k+3)))).direction) hi
  have inside : u.val ∈ S := slot 0 head hu
  have ranks := projected_rank_loss u S
  rw [if_pos inside] at ranks
  have input := I.val.property.2.1
  have output := J.property.2.1
  have card : K.card=(dropHeadIndices K).card+1 := by
    conv_lhs => rw [block_of_present_head K head,Finset.card_insert_of_notMem (by simp),Finset.card_map]
  change Module.finrank ℝ S=K.card+1 at input
  change Module.finrank ℝ (collectionSpan (projectedTail D u) (dropHeadIndices K))=(dropHeadIndices K).card+1 at output
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le
  · change collectionSpan (fun j => linearImage (tangentCoordinates u) (D j)) _ ≤ _
    rw [← collectionSpan_linearImage]
    exact Submodule.map_mono sub
  · change Module.finrank ℝ (S.map (tangentCoordinates u)) ≤ Module.finrank ℝ (collectionSpan (projectedTail D u) (dropHeadIndices K))
    exact (Nat.add_right_cancel (ranks.trans input)).le.trans_eq (card.trans output.symm)

end AFEquality.SubspaceProduct
