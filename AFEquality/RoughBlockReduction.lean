/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RoughBlockInduction
import AFEquality.CanonicalBlockTuple
import AFEquality.ThreeDimensionalBlock

/-! The rough-block reduction (§3 of the paper). A classification with
polyhedral maximal blocks gives the classification for arbitrary compact
convex reference bodies. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
variable {k : ℕ}

/-- The rough-block reduction, stated for the signed kernel: it suffices to
classify critical tuples whose entries in maximal critical sets are polytopes.
The free reference slots and the two comparison bodies may be arbitrary. -/
theorem critical_signed_blocks_of_block_polytopal (C : Fin k → Body (k+2)) (hc : CriticalCollection C)
    (classify : ∀ G : Fin k → Body (k+2), CriticalCollection G →
      (∀ (I : BlockIndex G) j, j ∈ I.val → IsPolytope (G j)) → ∀ X Y : Body (k+2),
      blockKernel G (asDifference X Y) → SignedBlockDecomposition G X Y)
    (X Y : Body (k+2)) (null : blockKernel C (asDifference X Y)) : SignedBlockDecomposition C X Y := by
  obtain ⟨M,body,areas⟩ := exists_compressed_blockTuple C hc
  have full : InteriorBlockBodies M := fun I => (body I).1
  let G := blockTuple C M
  let pos := tupleNormalization_pos C hc M full
  let f := asDifference X Y
  let p := fun I : BlockIndex C => selectedComponent C I G (pos I) f
  have rep (I : BlockIndex C) : selectedProjection C I G (pos I) f =
      (LinearMap.ker (shapeTests I.val.card)).mkQ (p I) :=
    (selectedComponent_class C I G (pos I) f).symm
  have mixed : blockKernel G f := by
    intro T
    change (∫ z, f.val z ∂(mixedAreaMeasure (Fin.cons T (blockTuple C M)))) = 0
    rw [areas]
    exact null T
  let v := f - ∑ I : BlockIndex C, selectedBlockLift I (p I)
  have res := blockTuple_projection_residual C hc M f pos p rep mixed
  apply signed_blocks_of_compressed_residual_linear C hc M areas (fun I => (body I).2) X Y null pos p rep
  apply rough_block_kernel_linear C hc M full v res.2 res.1
  intro B hB poly w kernel
  obtain ⟨U,V,e⟩ := w.property
  have pair : w = asDifference U V := Subtype.ext e
  let E := blockTuple C B
  have structureB := full_blockTuple_critical C hc B (fun I => ⟨0,hB I⟩)
  have polyE (J : BlockIndex E) (j) (mem : j ∈ J.val) : IsPolytope (E j) := by
    let I : BlockIndex C := ⟨J.val, (structureB.2.1 J.val).mp J.property⟩
    have eq : E j = I.embed (B I) := blockTuple_on C hc B I j mem
    rw [eq]
    exact isPolytope_linearImage _ (poly I)
  have dec := classify E structureB.1 polyE U V (pair ▸ kernel)
  exact canonical_residual_linear_on_blockTuple C hc B (fun I => ⟨0,hB I⟩)
    (tupleNormalization_pos C hc B hB) w U V pair dec

end AFEquality.SubspaceProduct
