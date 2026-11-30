/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BlockDomination
import AFEquality.CriticalBlockGeometry
import AFEquality.SubcriticalReduction

/-! Diagonal compression of critical blocks and invariance of the maximal critical sets. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped NNReal
variable {k n q d : ℕ}

/-- Every spanning intrinsic block can be replaced by copies of a single
full-dimensional intrinsic body, simultaneously for every choice of exterior bodies. -/
theorem diagonal_block_replacement (S : Submodule ℝ (Space (q+(d+1)+1)))
    (s : Module.finrank ℝ S = (d+1)+1) (h : Module.finrank ℝ Sᗮ = q)
    (A : Fin (d+1) → Body (d+2)) (sp : spanningSpherical (mixedAreaMeasure A : Measure (Sphere (d+2)))) :
    ∃ Q : Body (d+2), (0 : Space (d+2)) ∈ interior (Q : Set _) ∧
      mixedAreaMeasure (fun _ : Fin (d+1) => Q) = mixedAreaMeasure A ∧
      ∀ B : Fin q → Body (q+(d+1)+1),
        mixedAreaMeasure (Fin.append B (fun _ : Fin (d+1) => includeBody S s Q)) =
          mixedAreaMeasure (Fin.append B (includeBody S s ∘ A)) := by
  obtain ⟨Q,inside,eq⟩ := minkowski_existence (mixedAreaMeasure A : Measure (Sphere (d+2))) (mixedArea_centered A) sp
  refine ⟨Q,inside,FiniteMeasure.toMeasure_injective eq,?_⟩
  intro B
  let E : Fin 2 → Fin (d+1) → Body (d+2) := ![fun _ => Q,A]
  let a : Fin 2 → ℝ≥0 := ![1,0]
  let b : Fin 2 → ℝ≥0 := ![0,1]
  apply FiniteMeasure.toMeasure_injective
  have tr := ambient_block_measure_relation S s h E a b B
  have rel : (∑ j, a j • (mixedAreaMeasure (E j) : Measure (Sphere (d+2)))) =
      ∑ j, b j • (mixedAreaMeasure (E j) : Measure (Sphere (d+2))) := by
    simpa [E,a,b,Fin.sum_univ_succ] using eq
  simpa [E,a,b,Fin.sum_univ_succ,Function.comp_def] using tr rel

/-- Enlarging the directions in a critical collection preserves its maximal critical
sets when the enlargements stay within the span of each original maximal block. -/
theorem maximal_critical_preserved (C D : Fin k → Body n) (critical : CriticalCollection C)
    (inc : ∀ i, (affineSpan ℝ (C i : Set (Space n))).direction ≤ (affineSpan ℝ (D i : Set (Space n))).direction)
    (within : ∀ I, MaximalCriticalSet C I → ∀ i ∈ I,
      (affineSpan ℝ (D i : Set (Space n))).direction ≤ collectionSpan C I) :
    CriticalCollection D ∧ ∀ I, MaximalCriticalSet D I ↔ MaximalCriticalSet C I := by
  have spans (I : Finset (Fin k)) : collectionSpan C I ≤ collectionSpan D I :=
    Finset.sup_le (fun i hi => (inc i).trans
      (Finset.le_sup (f:=fun j => (affineSpan ℝ (D j : Set (Space n))).direction) hi))
  have ranks (I) : collectionRank C I ≤ collectionRank D I := Submodule.finrank_mono (spans I)
  have same (I) (hi : MaximalCriticalSet C I) : collectionRank D I = collectionRank C I := by
    exact congrArg (fun U : Submodule ℝ (Space n) => Module.finrank ℝ U)
      (le_antisymm (Finset.sup_le (within I hi)) (spans I))
  have crit (I) (hi : I.Nonempty) (he : collectionRank D I = I.card+1) :
      collectionRank C I = I.card+1 := le_antisymm ((ranks I).trans_eq he) (critical I hi)
  have push (I) (hi : MaximalCriticalSet C I) : MaximalCriticalSet D I :=
    ⟨hi.1,(same I hi).trans hi.2.1,fun J ij he => hi.2.2 J ij (crit J (hi.1.mono ij) he)⟩
  refine ⟨fun I hi => (critical I hi).trans (ranks I),fun I => ⟨?_,push I⟩⟩
  intro hi
  obtain ⟨J,ij,hJ⟩ := exists_maximalCriticalSet hi.1 (crit I hi.1 hi.2.1)
  have eq := hi.2.2 J ij (push J hJ).2.1
  exact eq ▸ hJ

theorem full_intrinsic_body_direction (S : Submodule ℝ (Space n)) (s : Module.finrank ℝ S = d)
    (Q : Body d) (inside : (interior (Q : Set (Space d))).Nonempty) :
    (affineSpan ℝ (includeBody S s Q : Set (Space n))).direction = S := by
  have top := Q.convex.interior_nonempty_iff_affineSpan_eq_top.mp inside
  have dir : (affineSpan ℝ (Q : Set (Space d))).direction = ⊤ := by rw [top,AffineSubspace.direction_top]
  let T := (includeCoordinates S s).toLinearMap
  calc
    (affineSpan ℝ (includeBody S s Q : Set (Space n))).direction =
        ((affineSpan ℝ (Q : Set (Space d))).direction).map T := by
      rw [direction_affineSpan,direction_affineSpan]
      exact T.toAffineMap.map_vectorSpan.symm
    _ = S := by rw [dir,Submodule.map_top,includeCoordinates_range]

/-- Replacing every slot of one maximal block by a body spanning that block
leaves the family of maximal critical sets exactly unchanged. -/
theorem replace_maximal_block (C : Fin k → Body n) (crit : CriticalCollection C)
    (I : Finset (Fin k)) (block : MaximalCriticalSet C I) (Q : Body n)
    (dir : (affineSpan ℝ (Q : Set (Space n))).direction = collectionSpan C I) :
    let D := I.piecewise (fun _ => Q) C
    CriticalCollection D ∧ ∀ J, MaximalCriticalSet D J ↔ MaximalCriticalSet C J := by
  classical
  apply maximal_critical_preserved C _ crit
  · intro i
    by_cases hi : i ∈ I
    · rw [Finset.piecewise_eq_of_mem _ _ _ hi,dir]
      exact Finset.le_sup (f:=fun j => (affineSpan ℝ (C j : Set (Space n))).direction) hi
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
  · intro J hJ i ij
    by_cases hi : i ∈ I
    · have eq : I = J := by
        by_contra neq
        exact (Finset.disjoint_left.mp (maximalCriticalSets_disjoint crit block hJ neq)) hi ij
      rw [Finset.piecewise_eq_of_mem _ _ _ hi,dir,eq]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
      exact Finset.le_sup (f:=fun j => (affineSpan ℝ (C j : Set (Space n))).direction) ij

end AFEquality.SubspaceProduct
