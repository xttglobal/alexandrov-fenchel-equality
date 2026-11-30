/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SimultaneousBlockCompression
import AFEquality.BlockProjectionContinuity
import AFEquality.CircumscribedBlocks

/-! Critical tuples with fixed free slots and variable full-dimensional
bodies in their maximal blocks, using the original ambient indexing. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set Filter MeasureTheory
open scoped Topology
variable {k : ℕ}

/-- Fill all maximal blocks and leave each free slot at its original value. -/
def blockTuple (C : Fin k → Body (k+2)) (M : (I : BlockIndex C) → Body (I.val.card+1)) (i : Fin k) : Body (k+2) :=
  if b : ∃ I : BlockIndex C, i ∈ I.val then b.choose.embed (M b.choose) else C i

theorem blockTuple_on (C : Fin k → Body (k+2)) (crit : CriticalCollection C)
    (M : (I : BlockIndex C) → Body (I.val.card+1)) (I : BlockIndex C) (i) (hi : i ∈ I.val) :
    blockTuple C M i = I.embed (M I) := by
  let b : ∃ J : BlockIndex C, i ∈ J.val := ⟨I,hi⟩
  have same : b.choose = I := by
    apply Subtype.ext
    by_contra different
    exact (Finset.disjoint_left.mp (maximalCriticalSets_disjoint crit b.choose.property I.property different)) b.choose_spec hi
  rw [blockTuple,dif_pos b,same]

theorem continuous_blockTuple (C : Fin k → Body (k+2)) :
    Continuous (blockTuple C) := by
  apply continuous_pi
  intro i
  by_cases b : ∃ I : BlockIndex C, i ∈ I.val
  · simp only [blockTuple,dif_pos b,BlockIndex.embed,includeBody]
    exact (continuous_linearImage_body _).comp (continuous_apply b.choose)
  · simp only [blockTuple,dif_neg b]
    exact continuous_const

theorem full_blockTuple_critical (C : Fin k → Body (k+2)) (crit : CriticalCollection C)
    (M : (I : BlockIndex C) → Body (I.val.card+1)) (full : ∀ I, (interior (M I : Set (Space (I.val.card+1)))).Nonempty) :
    CriticalCollection (blockTuple C M) ∧ (∀ J, MaximalCriticalSet (blockTuple C M) J ↔ MaximalCriticalSet C J) ∧
      ∀ I : BlockIndex C, collectionSpan (blockTuple C M) I.val = collectionSpan C I.val := by
  have dir (I : BlockIndex C) (i) (hi : i ∈ I.val) :
      (affineSpan ℝ (blockTuple C M i : Set (Space (k+2)))).direction = collectionSpan C I.val := by
    rw [blockTuple_on C crit M I i hi]
    exact full_intrinsic_body_direction _ _ _ (full I)
  have inc (i) : (affineSpan ℝ (C i : Set (Space (k+2)))).direction ≤
      (affineSpan ℝ (blockTuple C M i : Set (Space (k+2)))).direction := by
    by_cases b : ∃ I : BlockIndex C, i ∈ I.val
    · obtain ⟨I,h⟩ := b
      rw [dir I i h]
      exact Finset.le_sup (f:=fun j => (affineSpan ℝ (C j : Set (Space (k+2)))).direction) h
    · simp only [blockTuple,dif_neg b,le_refl]
  have proper := maximal_critical_preserved C _ crit inc (fun J h i hi => (dir ⟨J,h⟩ i hi).le)
  refine ⟨proper.1,proper.2,fun I => le_antisymm (Finset.sup_le fun i hi => (dir I i hi).le) ?_⟩
  exact Finset.sup_le fun i hi => (inc i).trans (Finset.le_sup (f:=fun j => (affineSpan ℝ (blockTuple C M j : Set (Space (k+2)))).direction) hi)

/-- Compression preserves every ambient mixed-area measure even when the
original bodies occupy the block directions only up to translation. -/
theorem exists_compressed_blockTuple (C : Fin k → Body (k+2)) (crit : CriticalCollection C) :
    ∃ M : (I : BlockIndex C) → Body (I.val.card+1),
      (∀ I, (0 : Space (I.val.card+1)) ∈ interior (M I : Set _) ∧
        mixedAreaMeasure (fun _ : Fin I.val.card => M I) = mixedAreaMeasure I.references) ∧
      ∀ X, mixedAreaMeasure (Fin.cons X (blockTuple C M)) = mixedAreaMeasure (Fin.cons X C) := by
  obtain ⟨M,G,full,sel,free,_,_,eq⟩ := compress_maximal_blocks C crit
  have same : blockTuple C M = G := by
    funext i
    by_cases b : ∃ I : BlockIndex C, i ∈ I.val
    · obtain ⟨I,hi⟩ := b
      exact (blockTuple_on C crit M I i hi).trans (sel I i hi).symm
    · rw [blockTuple,dif_neg b,free i (fun I hi => b ⟨I,hi⟩)]
  exact ⟨M,full,fun X => same ▸ eq X⟩

private theorem circumscribe_positive_dimension {d : ℕ} (hd : 0 < d) (M : Body (d+1))
    (full : (0 : Space (d+1)) ∈ interior (M : Set _)) :
    ∃ Q : ℕ → Body (d+1), Tendsto Q atTop (𝓝 M) ∧ ∀ j,
      IsPolytope (Q j) ∧ (0 : Space (d+1)) ∈ interior (Q j : Set _) ∧
      (mixedAreaMeasure (fun _ : Fin d => Q j)).toMeasure.support ⊆ (mixedAreaMeasure (fun _ : Fin d => M)).toMeasure.support := by
  cases d with
  | zero => omega
  | succ m =>
    obtain ⟨Q,lim,_,p⟩ := exists_circumscribed_block_polytopes M full
    exact ⟨Q,lim,fun j => ⟨(p j).1,(p j).2.1,(p j).2.2.2⟩⟩

/-- Approximate all blocks simultaneously, preserving criticality and every
block span along the sequence. -/
theorem exists_polytopal_block_approximation (C : Fin k → Body (k+2)) (crit : CriticalCollection C)
    (M : (I : BlockIndex C) → Body (I.val.card+1)) (full : ∀ I, (0 : Space (I.val.card+1)) ∈ interior (M I : Set _)) :
    ∃ Q : ℕ → (I : BlockIndex C) → Body (I.val.card+1), Tendsto Q atTop (𝓝 M) ∧
      Tendsto (fun j => blockTuple C (Q j)) atTop (𝓝 (blockTuple C M)) ∧
      (∀ j I, IsPolytope (Q j I) ∧ (0 : Space (I.val.card+1)) ∈ interior (Q j I : Set _) ∧
        (mixedAreaMeasure (fun _ : Fin I.val.card => Q j I)).toMeasure.support ⊆
          (mixedAreaMeasure (fun _ : Fin I.val.card => M I)).toMeasure.support) ∧
      ∀ j, CriticalCollection (blockTuple C (Q j)) ∧ (∀ J, MaximalCriticalSet (blockTuple C (Q j)) J ↔ MaximalCriticalSet C J) ∧
        ∀ I : BlockIndex C, collectionSpan (blockTuple C (Q j)) I.val = collectionSpan C I.val := by
  choose Q lim prop using fun I : BlockIndex C => circumscribe_positive_dimension (Finset.card_pos.mpr I.property.1) (M I) (full I)
  have cv : Tendsto (fun j I => Q I j) atTop (𝓝 M) := tendsto_pi_nhds.mpr lim
  exact ⟨fun j I => Q I j,cv,((continuous_blockTuple C).tendsto M).comp cv,fun j I => prop I j,
    fun j => full_blockTuple_critical C crit _ (fun I => ⟨0,(prop I j).2.1⟩)⟩

end AFEquality.SubspaceProduct
