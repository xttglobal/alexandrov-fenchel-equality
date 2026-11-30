/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.IndexedBlockContact
import AFEquality.SignedCriticalBlocks
import AFEquality.PlanarEqualityBase

/-! From signed critical kernels to Theorem 1 and the unrestricted equality criterion. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open MeasureTheory FacetMatrix.SimpleFacetChart
variable {k : ℕ}

theorem critical_intrinsic_iff_of_signed_kernel (C : Fin k → Body (k+2))
    (core : ∀ P Q, blockKernel C (asDifference P Q) → SignedBlockDecomposition C P Q)
    (P Q : Body (k+2)) (positive : 0 < afVolume P Q C) :
    AFEqualityCase P Q C ↔ IntrinsicDecomposition C P Q (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support := by
  refine ⟨fun equality => ?_,fun h => supported_decomposition_implies_equality C (equalityOn_of_intrinsicDecomposition C P Q _ h)⟩
  obtain ⟨a,ha,e⟩ := area_eq_after_dilation C P Q positive equality
  exact intrinsicDecomposition_of_signed_blocks C P Q ha (core _ _ ((blockKernel_asDifference C P _).mpr
    (FiniteMeasure.toMeasure_injective e)))

/-- The supported form of Theorem 1 follows from the arbitrary-body null-kernel decomposition
for the nonempty critical collections alone. The empty orthogonal quotient uses planar rigidity. -/
theorem supportedClassification_of_nonempty_signed_kernel
    (core : ∀ (k : ℕ) (C : Fin (k+1) → Body (k+3)), CriticalCollection C →
      ∀ P Q : Body (k+3), blockKernel C (asDifference P Q) → SignedBlockDecomposition C P Q) :
    SupportedClassification :=
  supportedClassification_of_nonempty_critical_intrinsic fun k C hc P Q positive equality =>
    (critical_intrinsic_iff_of_signed_kernel C (core k C hc) P Q positive).mp equality

/-- A zero mixed pairing attains equality in every dimension and for arbitrary bodies. -/
theorem equality_of_zero_pairing (C : Fin k → Body (k+2)) (P Q : Body (k+2)) (zero : afVolume P Q C = 0) :
    AFEqualityCase P Q C := by
  have af := alexandrov_fenchel k P Q C
  have nn (X : Body (k+2)) : 0 ≤ afVolume X X C := afVolume_nonneg_of_measure (mixedAreaMeasure_represents _) X
  change afVolume P Q C ^ 2 = _
  rw [zero,zero_pow (by decide : 2 ≠ 0)] at af ⊢
  exact le_antisymm (mul_nonneg (nn P) (nn Q)) af

/-- The unrestricted form of Theorem 1, using the canonical area measure in all ambient
dimensions from two onwards. Positive pairings have the supported decomposition, and
all zero pairings attain equality. -/
theorem equality_iff_zero_or_supported (classification : SupportedClassification)
    (C : Fin k → Body (k+2)) (P Q : Body (k+2)) :
    AFEqualityCase P Q C ↔ afVolume P Q C = 0 ∨ EqualityOn C P Q (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support := by
  refine ⟨fun h => ?_,fun h => h.elim (equality_of_zero_pairing C P Q) (supported_decomposition_implies_equality C)⟩
  rcases (afVolume_nonneg_of_measure (C:=C) (L:=Q) (mixedAreaMeasure_represents _) P).eq_or_lt with z|positive
  · exact Or.inl z.symm
  apply Or.inr
  cases k with
  | zero => exact equalityOn_of_intrinsicDecomposition C P Q _ (planar_intrinsic_decomposition C P Q positive h _)
  | succ k =>
    obtain ⟨μ,rep,e⟩ := classification k C
    have id := rep.unique (mixedAreaMeasure_represents (Fin.cons (ballBody _) C))
    exact id ▸ (e P Q positive).mp h

end AFEquality.SubspaceProduct
