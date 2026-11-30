/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CriticalSliceComparison
import AFEquality.ThreeDimensionalBlock

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {k n : ℕ}

private theorem finite_support_sum {ι : Type*} (W : Finset ι) (F : ι → Body n) (x : Space n) :
    h (∑ i ∈ W, F i) x=∑ i ∈ W, h (F i) x := by
  classical
  induction W using Finset.induction_on with
  | empty => simp
  | insert i W hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,h_add,ih]

theorem assemble_terminal_blocks (C : Fin k → Body (k+2)) (hc : CriticalCollection C) (G : BlockIndex C)
    (X Y : Body (k+2)) (s : Space (k+2)) (b : (I : BlockIndex C) → BalancedBlock I) (M N : Body (G.val.card+1))
    (null : afVolume X (ballBody _) C = afVolume Y (ballBody _) C)
    (val : ∀ z ∈ (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support,
      h X z.val-h Y z.val-⟪z.val,s⟫-offBlockSum G b z.val=h (G.embed M) z.val-h (G.embed N) z.val) :
    SignedBlockDecomposition C X Y := by
  classical
  let B := ballBody (k+2)
  let W := Finset.univ.erase G
  let p := fun I : BlockIndex C => I.embed (b I).P
  let q := fun I : BlockIndex C => I.embed (b I).Q
  let X' := X+∑ I ∈ W, q I
  let Y' := Y+∑ I ∈ W, p I
  have add (P Q : Body (k+2)) := afVolume_add_of_measure (mixedAreaMeasure_represents (Fin.cons B C)) P Q
  have same (V : Finset (BlockIndex C)) : afVolume (∑ I ∈ V, q I) B C = afVolume (∑ I ∈ V, p I) B C := by
    induction V using Finset.induction_on with
    | empty => simp
    | insert I V hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,add,add,ih]
      exact congrArg (·+_) (equal_pairings_of_intrinsic C I.val I.property.2.1 (b I).P (b I).Q (b I).balance B).symm
  have eq : afVolume X' B C=afVolume Y' B C := by rw [show X'=_ from rfl,show Y'=_ from rfl,add,add,null,same]
  have balanced := intrinsic_balance_of_supported_null C hc G.val G.property.2.1 X' Y' M N s eq (fun z hz => by
    have bnd := val z hz
    change h X z.val-h Y z.val-⟪z.val,s⟫-(∑ I ∈ W, (h (p I) z.val-h (q I) z.val))=_ at bnd
    rw [Finset.sum_sub_distrib] at bnd
    change h (X+_) z.val-h (Y+_) z.val=_
    rw [h_add,h_add,finite_support_sum,finite_support_sum]
    change _=⟪z.val,s⟫+(h (G.embed M) z.val-h (G.embed N) z.val)
    linarith only [bnd])
  let term : BalancedBlock G := ⟨M,N,balanced⟩
  let F := Function.update b G term
  refine ⟨s,F,fun z hz => ?_⟩
  rw [← split_block_sum G F]
  have other : offBlockSum G F z.val=offBlockSum G b z.val := by
    exact Finset.sum_congr rfl (fun I hi => congrArg (fun (b : BalancedBlock I) => b.eval z.val)
      (Function.update_of_ne (Finset.ne_of_mem_erase hi) term b))
  have gval : F G=term := Function.update_self .. 
  rw [other,gval]
  change _=⟪z.val,s⟫+(offBlockSum G b z.val+(h (G.embed M) z.val-h (G.embed N) z.val))
  linarith [val z hz]

end AFEquality.SubspaceProduct
