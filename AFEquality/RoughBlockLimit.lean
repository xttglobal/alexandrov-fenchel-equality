/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PartialBlockTuples
import AFEquality.IndexedResidual
import AFEquality.LinearSupportLimit

/-! The limit of the canonical decomposition at the end of the finite
replacement process. The limit residual has zero projection in every
maximal critical subspace. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
variable {k : ℕ}

/-- Remove all centered components computed from the same function and
the same tuple. This is the terminal canonical representative. -/
def canonicalRemainder (C : Fin k → Body (k+2)) (G : Fin k → Body (k+2))
    (pos : ∀ I : BlockIndex C, 0 < selectedNormalization C I G) (f : differenceSpace (k+2)) :
    differenceSpace (k+2) := f - ∑ I : BlockIndex C, intrinsicLift (collectionSpan C I.val) I.property.2.1 (selectedComponent C I G (pos I) f)

theorem canonicalRemainder_limit (C : Fin k → Body (k+2)) {Gs : ℕ → Fin k → Body (k+2)} {G : Fin k → Body (k+2)}
    (lim : Tendsto Gs atTop (𝓝 G)) (pj : ∀ j (I : BlockIndex C), 0 < selectedNormalization C I (Gs j))
    (pos : ∀ I : BlockIndex C, 0 < selectedNormalization C I G) {F : ℕ → differenceSpace (k+2)} {f : differenceSpace (k+2)}
    (bound : BoundedDifferenceSequence F) (conv : Tendsto (fun j => (F j).val) atTop (𝓝 f.val))
    (zero : ∀ I : BlockIndex C, selectedProjection C I G (pos I) f=0) :
    Tendsto (fun j => (canonicalRemainder C (Gs j) (pj j) (F j)).val) atTop (𝓝 f.val) := by
  classical
  have convF : Tendsto F atTop (𝓝 f) := tendsto_subtype_rng.mpr conv
  let term := fun (I : BlockIndex C) (j : ℕ) => intrinsicLift (collectionSpan C I.val) I.property.2.1
    (selectedComponent C I (Gs j) (pj j I) (F j))
  have each (I : BlockIndex C) : Tendsto (term I) atTop (𝓝 0) := by
    have res := (uniform_selected_residual_update C I lim (fun j => pj j I) (pos I) bound conv).1
    rw [selectedResidual_of_zero_projection C I G (pos I) f (zero I)] at res
    have small := convF.sub (tendsto_subtype_rng.mpr res)
    rw [sub_self] at small
    exact small.congr fun j => show F j - (F j - term I j) = term I j from sub_sub_cancel _ _
  have all := tendsto_finsetSum Finset.univ (fun I _ => each I)
  simp only [Finset.sum_const_zero] at all
  exact tendsto_subtype_rng.mp (by simpa only [sub_zero,canonicalRemainder,term] using convF.sub all)

theorem linear_from_canonical_remainders (C : Fin k → Body (k+2)) {Gs : ℕ → Fin k → Body (k+2)} {G : Fin k → Body (k+2)}
    (lim : Tendsto Gs atTop (𝓝 G)) (crit : CriticalCollection G) (pj : ∀ j (I : BlockIndex C), 0 < selectedNormalization C I (Gs j))
    (pos : ∀ I : BlockIndex C, 0 < selectedNormalization C I G) {F : ℕ → differenceSpace (k+2)} {f : differenceSpace (k+2)}
    (bound : BoundedDifferenceSequence F) (conv : Tendsto (fun j => (F j).val) atTop (𝓝 f.val))
    (zero : ∀ I : BlockIndex C, selectedProjection C I G (pos I) f=0)
    (lin : ∀ j, ∃ t : Space (k+2), ∀ u ∈ (mixedAreaMeasure (Fin.cons (ballBody _) (Gs j))).toMeasure.support,
      (canonicalRemainder C (Gs j) (pj j) (F j)).val u=⟪u.val,t⟫) :
    ∃ t : Space (k+2), ∀ u ∈ (mixedAreaMeasure (Fin.cons (ballBody _) G)).toMeasure.support, f.val u=⟪u.val,t⟫ :=
  critical_linear_on_support_of_limit lim crit (canonicalRemainder_limit C lim pj pos bound conv zero) lin

end AFEquality.SubspaceProduct
