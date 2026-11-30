/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SignedCriticalBlocks

/-! Identification of the intrinsic balanced functions before and after
freezing the entries of a polytopal maximal block. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {k : ℕ}

private theorem block_indices_agree {C Q : Fin k → Body (k+2)}
    (spans : ∀ I, collectionSpan Q I = collectionSpan C I) (I : Finset (Fin k)) :
    MaximalCriticalSet C I ↔ MaximalCriticalSet Q I := by
  have rank : collectionRank Q = collectionRank C := funext fun J =>
    congrArg (fun U : Submodule ℝ (Space (k+2)) => Module.finrank ℝ U) (spans J)
  unfold MaximalCriticalSet
  rw [rank]

private theorem include_eq_of_span_eq {n d : ℕ} {S T : Submodule ℝ (Space n)} (e : S = T)
    (ds : Module.finrank ℝ S = d) (dt : Module.finrank ℝ T = d) :
    includeBody S ds = includeBody T dt := by subst T; rfl

private theorem project_eq_of_span_eq {n d : ℕ} {S T : Submodule ℝ (Space n)} (e : S = T)
    (ds : Module.finrank ℝ S = d) (dt : Module.finrank ℝ T = d) :
    orthogonalBody S ds = orthogonalBody T dt := by subst T; rfl

private theorem transfer_frozen_block {C Q : Fin k → Body (k+2)}
    (spans : ∀ I, collectionSpan Q I = collectionSpan C I)
    (same : ∀ (I : BlockIndex C) j, j ∈ I.val → Q j = C j)
    (I : BlockIndex C) (J : BlockIndex Q) (eq : J.val = I.val) (g : BalancedBlock J) :
    ∃ b : BalancedBlock I, ∀ x, g.eval x = b.eval x := by
  obtain ⟨I,hi⟩ := I
  obtain ⟨J,hj⟩ := J
  change J = I at eq
  subst J
  let A : BlockIndex C := ⟨I,hi⟩
  let B : BlockIndex Q := ⟨I,hj⟩
  have p : orthogonalBody (collectionSpan Q I) hj.2.1 =
      orthogonalBody (collectionSpan C I) hi.2.1 :=
    project_eq_of_span_eq (spans I) _ _
  have refs : B.references = A.references := by
    funext j
    change orthogonalBody (collectionSpan Q I) hj.2.1 (Q _) =
      orthogonalBody (collectionSpan C I) hi.2.1 (C _)
    rw [p,same A _ (I.orderEmbOfFin_mem rfl j)]
  have val := g.balance
  change mixedVolume (Fin.cons g.P B.references) = mixedVolume (Fin.cons g.Q B.references) at val
  rw [refs] at val
  let b : BalancedBlock A := ⟨g.P,g.Q,val⟩
  have incl : includeBody (collectionSpan Q I) hj.2.1 = includeBody (collectionSpan C I) hi.2.1 :=
    include_eq_of_span_eq (spans I) _ _
  exact ⟨b,fun x => congrArg (fun E : Body (I.card+1) → Body (k+2) => h (E g.P) x-h (E g.Q) x) incl⟩

private theorem sum_reindex_witness {α β X : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : α → Type*) (v : (i : α) → P i → X → ℝ) (w : β → X → ℝ)
    (h : ∀ i, ∃ b : P i, ∀ x, w (e i) x = v i b x) :
    ∃ b : (i : α) → P i, ∀ x, ∑ j, w j x = ∑ i, v i (b i) x := by
  choose b per using h
  exact ⟨b,fun x => (e.sum_comp (fun j => w j x)).symm.trans
    (Finset.sum_congr rfl (fun i _ => per i x))⟩

private theorem sum_subtype_witness {α X : Type*} (p q : α → Prop)
    [Fintype (Subtype p)] [Fintype (Subtype q)] (pred : ∀ i, p i ↔ q i)
    (P : Subtype p → Type*) (v : (i : Subtype p) → P i → X → ℝ) (w : Subtype q → X → ℝ)
    (h : ∀ (i : Subtype p) (j : Subtype q), j.val = i.val → ∃ b : P i, ∀ x, w j x = v i b x) :
    ∃ b : (i : Subtype p) → P i, ∀ x, ∑ j, w j x = ∑ i, v i (b i) x := by
  let e := Equiv.subtypeEquivRight pred
  exact sum_reindex_witness e P v w (fun i => h i (e i) rfl)

/-- Reindex a decomposition at the frozen tuple by the maximal blocks of
the original tuple. Every individual included support difference keeps the
same value in every direction. -/
theorem reindex_frozen_blocks (C Q : Fin k → Body (k+2))
    (spans : ∀ I, collectionSpan Q I = collectionSpan C I)
    (same : ∀ (I : BlockIndex C) j, j ∈ I.val → Q j = C j)
    (g : (J : BlockIndex Q) → BalancedBlock J) :
    ∃ b : (I : BlockIndex C) → BalancedBlock I,
      ∀ x : Space (k+2), ∑ J, (g J).eval x = ∑ I, (b I).eval x := by
  exact sum_subtype_witness (MaximalCriticalSet C) (MaximalCriticalSet Q) (block_indices_agree spans)
    (fun I => BalancedBlock I) (fun I b x => b.eval x) (fun J x => (g J).eval x)
    (fun I J h => transfer_frozen_block spans same I J h (g J))

end AFEquality.SubspaceProduct
