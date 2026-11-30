/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CriticalDegeneratePairs
import AFEquality.SubcriticalClassification

/-! Normalize intrinsic critical-subspace decompositions into the supported
witnesses of Theorem 1. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped RealInnerProductSpace

variable {k n m : ℕ}

private theorem support_sum (s : Finset (Fin m)) (D : Fin m → Body n) (u : Space n) :
    h (∑ i ∈ s, D i) u = ∑ i ∈ s, h (D i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi h => simp [hi,h]

private theorem remove_translates (C : Fin k → Body (k+2)) (M N : Fin m → Body (k+2))
    (hh : ∀ i, (∃ v, M i = N i + pointBody v) ∨ DegeneratePair C (M i) (N i)) :
    ∃ (v : Space (k+2)) (t : ℕ) (P Q : Fin t → Body (k+2)), (∀ i, DegeneratePair C (P i) (Q i)) ∧
      ∀ u : Space (k+2), ∑ i, (h (M i) u - h (N i) u) = ⟪u,v⟫ + ∑ i, (h (P i) u - h (Q i) u) := by
  induction m with
  | zero => exact ⟨0,0,Fin.elim0,Fin.elim0,fun i => i.elim0,by simp⟩
  | succ m ih =>
    obtain ⟨v,t,P,Q,hpq,hs⟩ := ih (M ∘ Fin.succ) (N ∘ Fin.succ) (fun i => hh i.succ)
    rcases hh 0 with ⟨w, hw⟩ | hd
    · refine ⟨w+v,t,P,Q,hpq,fun u => ?_⟩
      rw [Fin.sum_univ_succ, hw, h_add, h_point, inner_add_right]
      have e := hs u
      simp only [Function.comp_apply] at e
      rw [e]
      ring
    · refine ⟨v,t+1,Fin.cons (M 0) P,Fin.cons (N 0) Q,fun i => Fin.cases hd hpq i,fun u => ?_⟩
      conv_lhs => rw [Fin.sum_univ_succ]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      have e := hs u
      simp only [Function.comp_apply] at e
      rw [e]
      ring

private theorem includeBody_translate (S : Submodule ℝ (Space n)) (d : Module.finrank ℝ S = m)
    (P : Body m) (v : Space m) : includeBody S d (P+pointBody v) =
      includeBody S d P + pointBody (includeCoordinates S d v) := by
  rw [includeBody,linearImage_add]
  congr 1
  apply SetLike.coe_injective
  exact image_singleton

/-- An intrinsic decomposition is the difference-of-support-functions identity on the specified
set of directions, with each summand balanced against its own maximal critical subfamily. -/
def IntrinsicDecomposition (C : Fin k → Body (k+2)) (K L : Body (k+2)) (U : Set (Sphere (k+2))) : Prop :=
  ∃ (a : ℝ) (_ : 0 < a) (v : Space (k+2)) (m : ℕ) (I : Fin m → Finset (Fin k))
    (hm : ∀ i, MaximalCriticalSet C (I i)) (M N : (i : Fin m) → Body ((I i).card+1)),
    (∀ i, mixedVolume (Fin.cons (M i) (orthogonalBody (collectionSpan C (I i)) (hm i).2.1 ∘ C ∘ (I i).orderEmbOfFin rfl)) =
      mixedVolume (Fin.cons (N i) (orthogonalBody (collectionSpan C (I i)) (hm i).2.1 ∘ C ∘ (I i).orderEmbOfFin rfl))) ∧
    ∀ u ∈ U, h K u.val - a * h L u.val = ⟪u.val,v⟫ + ∑ i,
      (h (includeBody (collectionSpan C (I i)) (hm i).2.1 (M i)) u.val -
        h (includeBody (collectionSpan C (I i)) (hm i).2.1 (N i)) u.val)

/-- Intrinsic decompositions give ordinary support witnesses. All translation summands are absorbed
into the single translation vector. Every remaining pair is globally degenerate. -/
theorem equalityOn_of_intrinsicDecomposition (C : Fin k → Body (k+2)) (K L : Body (k+2))
    (U : Set (Sphere (k+2))) (dec : IntrinsicDecomposition C K L U) : EqualityOn C K L U := by
  classical
  obtain ⟨a,ha,v,m,I,hm,M,N,bal,val⟩ := dec
  let j := fun i => includeBody (collectionSpan C (I i)) (hm i).2.1
  let P := fun i => j i (M i)
  let Q := fun i => j i (N i)
  have pair (i : Fin m) : (∃ v, P i = Q i + pointBody v) ∨ DegeneratePair C (P i) (Q i) := by
    by_cases ht : ∃ w, M i = N i + pointBody w
    · obtain ⟨w,hw⟩ := ht
      exact Or.inl ⟨_,by change j i (M i) = _; rw [hw]; exact includeBody_translate _ _ _ _⟩
    · exact Or.inr (degeneratePair_of_intrinsic C (I i) (hm i).2.1 (M i) (N i) ht (bal i))
  obtain ⟨w,t,M',N',hd,hs⟩ := remove_translates C P Q pair
  refine ⟨a,ha,v+w,t,M',N',hd,fun u hu => ?_⟩
  change h (K+∑ i, N' i) u.val = h (a • L + pointBody (v+w) + ∑ i, M' i) u.val
  rw [h_add,h_add,h_add,h_point,h_smul ha.le,inner_add_right,support_sum,support_sum]
  have H := val u hu
  change h K u.val - a*h L u.val = ⟪u.val,v⟫ + ∑ i, (h (P i) u.val - h (Q i) u.val) at H
  rw [hs,Finset.sum_sub_distrib] at H
  linarith only [H]

/-- Deduction of the supported form of Theorem 1 from intrinsic decomposition in
the critical case. -/
theorem supportedClassification_of_intrinsicDecomposition
    (core : ∀ {m : ℕ} (D : Fin m → Body (m+2)), CriticalCollection D → ∀ P Q : Body (m+2),
      0 < afVolume P Q D → AFEqualityCase P Q D →
        IntrinsicDecomposition D P Q (mixedAreaMeasure (Fin.cons (ballBody _) D) : Measure (Sphere (m+2))).support) :
    SupportedClassification :=
  supportedClassification_of_critical fun D hc P Q hp he =>
    equalityOn_of_intrinsicDecomposition D P Q _ (core D hc P Q hp he)

end AFEquality.SubspaceProduct
