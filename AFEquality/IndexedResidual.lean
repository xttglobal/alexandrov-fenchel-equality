/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.IndexedBlockProjection
import AFEquality.BlockResidual

/-! Convergence and constituent bounds for the original-index residual updates. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set Filter
open scoped Topology
variable {k q d n : ℕ}

def positiveCenteredDifference (d : ℕ) (hd : 0 < d) : ShapeQuotient d →ₗ[ℝ] differenceSpace (d+1) := by
  cases d with
  | zero => omega
  | succ m => exact centeredDifference m

@[simp] theorem positiveCenteredDifference_class (hd : 0 < d) (t : ShapeQuotient d) :
    (LinearMap.ker (shapeTests d)).mkQ (positiveCenteredDifference d hd t) = t := by
  cases d with
  | zero => omega
  | succ m => exact centeredDifference_class t

/-- The canonically centered coefficient of the selected original-index block. -/
def selectedComponent (C : Fin k → Body (k+2)) (I : BlockIndex C) (G : Fin k → Body (k+2))
    (pos : 0 < selectedNormalization C I G) : differenceSpace (k+2) →ₗ[ℝ] differenceSpace (I.val.card+1) :=
  (positiveCenteredDifference _ (Finset.card_pos.mpr I.property.1)).comp (selectedProjection C I G pos)

@[simp] theorem selectedComponent_class (C : Fin k → Body (k+2)) (I : BlockIndex C) (G : Fin k → Body (k+2))
    (pos : 0 < selectedNormalization C I G) (f : differenceSpace (k+2)) :
    (LinearMap.ker (shapeTests I.val.card)).mkQ (selectedComponent C I G pos f) = selectedProjection C I G pos f :=
  positiveCenteredDifference_class .. 

/-- Remove the centered representative, lifted into the ambient space. -/
def selectedResidual (C : Fin k → Body (k+2)) (I : BlockIndex C) (G : Fin k → Body (k+2))
    (pos : 0 < selectedNormalization C I G) : differenceSpace (k+2) →ₗ[ℝ] differenceSpace (k+2) :=
  LinearMap.id - (intrinsicLift (collectionSpan C I.val) I.property.2.1).comp (selectedComponent C I G pos)

@[simp] theorem selectedResidual_of_zero_projection (C : Fin k → Body (k+2)) (I : BlockIndex C) (G : Fin k → Body (k+2))
    (pos : 0 < selectedNormalization C I G) (f : differenceSpace (k+2)) (hz : selectedProjection C I G pos f = 0) :
    selectedResidual C I G pos f = f := by simp [selectedResidual,selectedComponent,hz]

private theorem reordered_self (count : n=q+d) (S : Submodule ℝ (Space (n+1)))
    (s : Module.finrank ℝ S = d+1) (c : Module.finrank ℝ Sᗮ = q) (B : Fin q → Body (n+1))
    (pos : 0 < exteriorNormalization S c B) (p : differenceSpace (d+1)) :
    reorderedProjection count S s c B pos (intrinsicLift S s p) = (LinearMap.ker (shapeTests d)).mkQ p := by
  subst n
  exact projection_lift_self S s c B pos p

@[simp] theorem selectedProjection_residual (C : Fin k → Body (k+2)) (I : BlockIndex C) (G : Fin k → Body (k+2))
    (pos : 0 < selectedNormalization C I G) (f : differenceSpace (k+2)) :
    selectedProjection C I G pos (selectedResidual C I G pos f) = 0 := by
  change selectedProjection C I G pos (f - intrinsicLift _ _ (selectedComponent C I G pos f)) = 0
  rw [map_sub]
  have e : selectedProjection C I G pos (intrinsicLift _ _ (selectedComponent C I G pos f)) =
      (LinearMap.ker (shapeTests I.val.card)).mkQ (selectedComponent C I G pos f) := reordered_self .. 
  rw [e,selectedComponent_class,sub_self]

private theorem reordered_residual_update (count : n=q+d) (hd : 0 < d) (S : Submodule ℝ (Space (n+1)))
    (s : Module.finrank ℝ S = d+1) (c : Module.finrank ℝ Sᗮ=q) {Bs : ℕ → Fin q → Body (n+1)}
    {B : Fin q → Body (n+1)} (hb : Tendsto Bs atTop (𝓝 B)) (ps : ∀ j, 0 < exteriorNormalization S c (Bs j))
    (p : 0 < exteriorNormalization S c B) {F : ℕ → differenceSpace (n+1)} {f : differenceSpace (n+1)}
    (bf : BoundedDifferenceSequence F) (hf : Tendsto (fun j => (F j).val) atTop (𝓝 f.val)) :
    let res (B : Fin q → Body (n+1)) (pos : 0 < exteriorNormalization S c B) (v : differenceSpace (n+1)) :=
      v - intrinsicLift S s (positiveCenteredDifference d hd (reorderedProjection count S s c B pos v))
    Tendsto (fun j => (res (Bs j) (ps j) (F j)).val) atTop (𝓝 (res B p f).val) ∧
      BoundedDifferenceSequence (fun j => res (Bs j) (ps j) (F j)) := by
  subst n
  cases d with
  | zero => omega
  | succ m => exact uniform_block_residual_update S s c hb ps p bf hf

theorem uniform_selected_residual_update (C : Fin k → Body (k+2)) (I : BlockIndex C)
    {Gs : ℕ → Fin k → Body (k+2)} {G : Fin k → Body (k+2)} (hG : Tendsto Gs atTop (𝓝 G))
    (ps : ∀ j, 0 < selectedNormalization C I (Gs j)) (p : 0 < selectedNormalization C I G)
    {F : ℕ → differenceSpace (k+2)} {f : differenceSpace (k+2)} (bf : BoundedDifferenceSequence F)
    (hf : Tendsto (fun j => (F j).val) atTop (𝓝 f.val)) :
    Tendsto (fun j => (selectedResidual C I (Gs j) (ps j) (F j)).val) atTop (𝓝 (selectedResidual C I G p f).val) ∧
      BoundedDifferenceSequence (fun j => selectedResidual C I (Gs j) (ps j) (F j)) := by
  have hB : Tendsto (fun j => exteriorSlots I.val (Gs j)) atTop (𝓝 (exteriorSlots I.val G)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact tendsto_const_nhds
    · exact tendsto_pi_nhds.mp hG _
  have count : k+1 = (I.valᶜ.card+1)+I.val.card := by
    have e : I.valᶜ.card+I.val.card = k := by simp
    omega
  exact reordered_residual_update count (Finset.card_pos.mpr I.property.1) _ I.property.2.1
    (critical_complement_dimension C I.val I.property.2.1) hB ps p bf hf

theorem positive_full_blockNormalization (C : Fin k → Body (k+2)) (crit : CriticalCollection C) (I : BlockIndex C)
    (M : (J : BlockIndex C) → Body (J.val.card+1)) (full : ∀ J, (interior (M J : Set (Space (J.val.card+1)))).Nonempty) :
    0 < selectedNormalization C I (blockTuple C M) := by
  obtain ⟨cg,mg,sg⟩ := full_blockTuple_critical C crit M full
  exact selectedNormalization_positive C I _ cg ((mg I.val).mpr I.property) (sg I)

/-- The update for convergent, full-dimensional diagonal block bodies with their
positive normalizations and original order of the ambient reference tuple. -/
theorem uniform_blockTuple_residual_update (C : Fin k → Body (k+2)) (crit : CriticalCollection C) (I : BlockIndex C)
    {Ms : ℕ → (J : BlockIndex C) → Body (J.val.card+1)} {M : (J : BlockIndex C) → Body (J.val.card+1)}
    (hM : Tendsto Ms atTop (𝓝 M)) (hs : ∀ j J, (interior (Ms j J : Set (Space (J.val.card+1)))).Nonempty)
    (h : ∀ J, (interior (M J : Set (Space (J.val.card+1)))).Nonempty)
    {F : ℕ → differenceSpace (k+2)} {f : differenceSpace (k+2)} (bf : BoundedDifferenceSequence F)
    (hf : Tendsto (fun j => (F j).val) atTop (𝓝 f.val)) :
    Tendsto (fun j => (selectedResidual C I (blockTuple C (Ms j)) (positive_full_blockNormalization C crit I _ (hs j)) (F j)).val)
      atTop (𝓝 (selectedResidual C I (blockTuple C M) (positive_full_blockNormalization C crit I _ h) f).val) ∧
    BoundedDifferenceSequence (fun j => selectedResidual C I (blockTuple C (Ms j))
      (positive_full_blockNormalization C crit I _ (hs j)) (F j)) :=
  uniform_selected_residual_update C I (((continuous_blockTuple C).tendsto M).comp hM) _ _ bf hf

end AFEquality.SubspaceProduct
