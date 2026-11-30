/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RoughBlockLimit
import AFEquality.IndexedBlockContact

/-! Finite replacement of the maximal critical blocks by circumscribed
polytopes. Each residual lies in the kernel at the tuple where it is used. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
variable {k : ℕ}

theorem kernel_after_finite_block_replacement (C : Fin k → Body (k+2)) (hc : CriticalCollection C)
    (M : BlockBodies C) (full : InteriorBlockBodies M) (Q : ℕ → BlockBodies C) (qfull : ∀ j, InteriorBlockBodies (Q j))
    (lim : Tendsto Q atTop (𝓝 M)) (sub : ∀ j (I : BlockIndex C),
      (mixedAreaMeasure (fun _ : Fin I.val.card => Q j I)).toMeasure.support ⊆
      (mixedAreaMeasure (fun _ : Fin I.val.card => M I)).toMeasure.support)
    (v : differenceSpace (k+2)) (nul : blockKernel (blockTuple C M) v)
    (zero : ∀ I : BlockIndex C, selectedProjection C I (blockTuple C M) (tupleNormalization_pos C hc M full I) v=0) :
    ∃ F : ℕ → differenceSpace (k+2), BoundedDifferenceSequence F ∧
      Tendsto (fun j => (F j).val) atTop (𝓝 v.val) ∧ ∀ j, blockKernel (blockTuple C (Q j)) (F j) := by
  classical
  let A := fun (W : Finset (BlockIndex C)) (j : ℕ) => partialBlockBodies M (Q j) W
  have processed (W : Finset (BlockIndex C)) : ∃ F : ℕ → differenceSpace (k+2), BoundedDifferenceSequence F ∧
      Tendsto (fun j => (F j).val) atTop (𝓝 v.val) ∧ ∀ j, blockKernel (blockTuple C (A W j)) (F j) := by
    induction W using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => v,boundedDifferenceSequence_const v,tendsto_const_nhds,fun j => by simpa only [A,partialBlockBodies_empty] using nul⟩
    | @insert I W fresh ih =>
      obtain ⟨F,bounded,converges,exactKernel⟩ := ih
      have interiors (j : ℕ) : InteriorBlockBodies (A W j) := partialBlockBodies_interior M (Q j) full (qfull j) W
      let pos := fun j => tupleNormalization_pos C hc (A W j) (interiors j) I
      let res := fun j => selectedResidual C I (blockTuple C (A W j)) (pos j) (F j)
      have stages := tendsto_partialBlockBodies M Q lim W
      have groups := ((continuous_blockTuple C).tendsto M).comp stages
      obtain ⟨conv,nextBound⟩ := uniform_selected_residual_update C I groups pos (tupleNormalization_pos C hc M full I) bounded converges
      rw [selectedResidual_of_zero_projection C I _ _ v (zero I)] at conv
      refine ⟨res,nextBound,conv,fun j => ?_⟩
      have same : A W j I=M I := if_neg fresh
      have support : (mixedAreaMeasure (fun _ : Fin I.val.card => Q j I)).toMeasure.support ⊆
          (mixedAreaMeasure (fun _ : Fin I.val.card => A W j I)).toMeasure.support := by rw [same]; exact sub j I
      have contact := selected_residual_contact C hc I (A W j) (interiors j) (Q j I) (qfull j I) support (pos j)
        (F j) (selectedComponent C I (blockTuple C (A W j)) (pos j) (F j))
        (exactKernel j) (selectedComponent_class C I _ (pos j) (F j)).symm
      change blockKernel (blockTuple C (partialBlockBodies M (Q j) (insert I W))) (res j)
      rw [partialBlockBodies_insert]
      exact contact
  obtain ⟨F,bd,cv,kernel⟩ := processed Finset.univ
  exact ⟨F,bd,cv,fun j => by simpa only [A,partialBlockBodies_univ] using kernel j⟩

/-- The terminal canonical identity for polytopal blocks implies linearity
of every residual with zero projections at the original full block bodies. -/
theorem rough_block_kernel_linear (C : Fin k → Body (k+2)) (hc : CriticalCollection C)
    (M : BlockBodies C) (full : InteriorBlockBodies M) (v : differenceSpace (k+2))
    (nul : blockKernel (blockTuple C M) v)
    (zero : ∀ I : BlockIndex C, selectedProjection C I (blockTuple C M) (tupleNormalization_pos C hc M full I) v=0)
    (canonical : ∀ (P : BlockBodies C) (hP : InteriorBlockBodies P), (∀ I, IsPolytope (P I)) → ∀ f : differenceSpace (k+2),
      blockKernel (blockTuple C P) f → ∃ s : Space (k+2), ∀ z ∈
        (mixedAreaMeasure (Fin.cons (ballBody _) (blockTuple C P))).toMeasure.support,
        (canonicalRemainder C (blockTuple C P) (tupleNormalization_pos C hc P hP) f).val z=⟪z.val,s⟫) :
    ∃ s : Space (k+2), ∀ z ∈ (mixedAreaMeasure (Fin.cons (ballBody _) (blockTuple C M))).toMeasure.support, v.val z=⟪z.val,s⟫ := by
  obtain ⟨Q,lim,groups,prop,_⟩ := exists_polytopal_block_approximation C hc M full
  have qfull (j) : InteriorBlockBodies (Q j) := fun I => (prop j I).2.1
  obtain ⟨F,bd,cv,exactKernel⟩ := kernel_after_finite_block_replacement C hc M full Q qfull lim
    (fun j I => (prop j I).2.2) v nul zero
  apply linear_from_canonical_remainders C groups (full_blockTuple_critical C hc M (fun I => ⟨0,full I⟩)).1
    (fun j => tupleNormalization_pos C hc (Q j) (qfull j)) (tupleNormalization_pos C hc M full) bd cv zero
  exact fun j => canonical (Q j) (qfull j) (fun I => (prop j I).1) (F j) (exactKernel j)

end AFEquality.SubspaceProduct
