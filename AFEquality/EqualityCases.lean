/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolytopalBlockKernel
import AFEquality.RoughBlockReduction
import AFEquality.SignedClassificationEndpoint

/-! The equality cases of the Alexandrov–Fenchel inequality on the
support of the ball-reference mixed area measure, for arbitrary compact
convex bodies in Euclidean space. -/

noncomputable section
namespace AFEquality
open MeasureTheory SubspaceProduct

/-- The null differences in a critical tuple are exactly the supported
translations and intrinsically balanced components of its maximal blocks. -/
theorem critical_kernel_iff_signed_blocks {k : ℕ} (C : Fin k → Body (k+2))
    (hc : CriticalCollection C) (K L : Body (k+2)) :
    blockKernel C (asDifference K L) ↔ SignedBlockDecomposition C K L := by
  constructor
  · apply critical_signed_blocks_of_block_polytopal C hc _ K L
    intro G hg poly X Y null
    exact theoremE G hg poly X Y (congrArg FiniteMeasure.toMeasure ((blockKernel_asDifference G X Y).mp null))
  · intro dec
    exact (blockKernel_asDifference C K L).mpr (FiniteMeasure.toMeasure_injective (area_eq_of_signed_blocks C K L dec))

/-- Theorem 1 at positive pairing. The supported equality classification
holds in every ambient dimension at least three for arbitrary compact
convex bodies. -/
theorem supported_classification : SupportedClassification :=
  supportedClassification_of_nonempty_signed_kernel fun _ C hc K L => (critical_kernel_iff_signed_blocks C hc K L).mp

/-- Theorem 1 in the canonical-measure form, including dimension two and zero mixed pairing. -/
theorem alexandrov_fenchel_equality_iff {k : ℕ} (C : Fin k → Body (k+2)) (K L : Body (k+2)) :
    AFEqualityCase K L C ↔ afVolume K L C = 0 ∨ EqualityOn C K L (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support :=
  equality_iff_zero_or_supported supported_classification C K L

end AFEquality
