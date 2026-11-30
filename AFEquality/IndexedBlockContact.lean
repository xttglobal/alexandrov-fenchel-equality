/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.IndexedBlockProjection

/-! A zero projected component allows replacement of a diagonal maximal
block in the tuple, with its original ordering. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory Metric
open scoped Topology
variable {k : ℕ}

private theorem diagonal_full_spans {r : ℕ} (A : Body (r+1)) (full : (interior (A : Set (Space (r+1)))).Nonempty) :
    spanningSpherical (mixedAreaMeasure (fun _ : Fin r => A)).toMeasure := by
  apply critical_area_support_spans
  intro J nonempty
  have top := A.convex.interior_nonempty_iff_affineSpan_eq_top.mp full
  change J.card+1 ≤ Module.finrank ℝ (J.sup (fun _ => (affineSpan ℝ (A : Set (Space (r+1)))).direction) : Submodule ℝ (Space (r+1)))
  rw [Finset.sup_const nonempty,top,AffineSubspace.direction_top,finrank_top,finrank_euclideanSpace,Fintype.card_fin]
  have h := J.card_le_univ
  simpa using h

private theorem balls_positive (D : Fin k → Body (k+2)) (crit : CriticalCollection D) :
    0 < afVolume (ballBody _) (ballBody _) D := by
  apply afVolume_nonpoint_ball_pos D crit
  have full : (interior (ballBody (k+2) : Set (Space (k+2)))).Nonempty :=
    ⟨0,(isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall) (mem_ball_self zero_lt_one)⟩
  rw [(ballBody _).convex.interior_nonempty_iff_affineSpan_eq_top.mp full,AffineSubspace.direction_top,
    finrank_top,finrank_euclideanSpace,Fintype.card_fin]
  omega

private theorem positive_block_contact {r q : ℕ} (hd : 0 < r) (count : k=q+r)
    (S : Submodule ℝ (Space (k+2))) (s : Module.finrank ℝ S = r+1) (c : Module.finrank ℝ Sᗮ = q+1)
    (R : Fin q → Body (k+2)) (D : (Fin r → Body (r+1)) → Fin k → Body (k+2))
    (order : ∀ A, (List.ofFn (D A)).Perm (List.ofFn R ++ List.ofFn (includeBody S s ∘ A)))
    (P Q : Body (k+2)) (M N : Body (r+1)) (fullM : (0 : Space (r+1)) ∈ interior (M : Set _))
    (fullN : (0 : Space (r+1)) ∈ interior (N : Set _))
    (sub : (mixedAreaMeasure (fun _ : Fin r => N)).toMeasure.support ⊆ (mixedAreaMeasure (fun _ : Fin r => M)).toMeasure.support)
    (primitive : ∀ A, afVolume P (ballBody _) (D A) = afVolume Q (ballBody _) (D A))
    (critical : ∀ A : Body (r+1), (0 : Space (r+1)) ∈ interior (A : Set _) → CriticalCollection (D (fun _ => A)))
    (kernel : mixedAreaMeasure (Fin.cons P (D (fun _ => M))) = mixedAreaMeasure (Fin.cons Q (D (fun _ => M)))) :
    mixedAreaMeasure (Fin.cons P (D (fun _ => N))) = mixedAreaMeasure (Fin.cons Q (D (fun _ => N))) := by
  cases r with
  | zero => omega
  | succ d =>
    apply FiniteMeasure.toMeasure_injective
    exact replace_block_preserves_kernel count S s c R D order P Q (fun _ => M) (fun _ => N)
      (diagonal_full_spans M ⟨0,fullM⟩) sub primitive (fun A h => balls_positive _ (critical A h))
      (balls_positive _ (critical M fullM)) (balls_positive _ (critical N fullN)) (congrArg FiniteMeasure.toMeasure kernel)

/-- Contact in the original tuple, with all positivity and spanning inputs
discharged by criticality and the interiors of the block bodies. -/
theorem selected_block_contact (C : Fin k → Body (k+2)) (hc : CriticalCollection C) (I : BlockIndex C)
    (M : (J : BlockIndex C) → Body (J.val.card+1)) (full : ∀ J, (0 : Space (J.val.card+1)) ∈ interior (M J : Set _))
    (N : Body (I.val.card+1)) (fullN : (0 : Space (I.val.card+1)) ∈ interior (N : Set _))
    (sub : (mixedAreaMeasure (fun _ : Fin I.val.card => N)).toMeasure.support ⊆ (mixedAreaMeasure (fun _ : Fin I.val.card => M I)).toMeasure.support)
    (P Q : Body (k+2)) (pos : 0 < selectedNormalization C I (blockTuple C M))
    (zero : selectedProjection C I (blockTuple C M) pos (asDifference P Q) = 0)
    (eq : mixedAreaMeasure (Fin.cons P (blockTuple C M)) = mixedAreaMeasure (Fin.cons Q (blockTuple C M))) :
    mixedAreaMeasure (Fin.cons P (blockTuple C (Function.update M I N))) =
      mixedAreaMeasure (Fin.cons Q (blockTuple C (Function.update M I N))) := by
  classical
  let G := blockTuple C M
  let T := testBlockTuple C I G
  have updated (A : Body (I.val.card+1)) : T (fun _ => A) = blockTuple C (Function.update M I A) :=
    testBlockTuple_diagonal C hc I M A
  have updateSelf : Function.update M I (M I) = M := Function.update_eq_self I M
  have critical (A : Body (I.val.card+1)) (hi : (0 : Space (I.val.card+1)) ∈ interior (A : Set _)) :
      CriticalCollection (T (fun _ => A)) := by
    rw [updated]
    apply (full_blockTuple_critical C hc _ ?_).1
    intro J
    by_cases e : J=I
    · subst J
      rw [Function.update_self]
      exact ⟨0,hi⟩
    · rw [Function.update_of_ne e]
      exact ⟨0,full J⟩
  have card : I.valᶜ.card+I.val.card=k := by simp
  have next := positive_block_contact (Finset.card_pos.mpr I.property.1) card.symm (collectionSpan C I.val) I.property.2.1
    (critical_complement_dimension C I.val I.property.2.1) (G ∘ I.valᶜ.orderEmbOfFin rfl) T (testBlockTuple_order C I G)
    P Q (M I) N (full I) fullN sub (primitive_of_selectedProjection_zero C I G pos P Q zero) critical
    (by simpa only [updated,updateSelf] using eq)
  rwa [updated] at next

/-- The zero mixed-area condition for an ambient support difference in all
free slots. -/
def blockKernel (G : Fin k → Body (k+2)) (f : differenceSpace (k+2)) : Prop :=
  ∀ T, (∫ u, f.val u ∂(mixedAreaMeasure (Fin.cons T G))) = 0

theorem blockKernel_asDifference (G : Fin k → Body (k+2)) (P Q : Body (k+2)) :
    blockKernel G (asDifference P Q) ↔ mixedAreaMeasure (Fin.cons P G) = mixedAreaMeasure (Fin.cons Q G) := by
  have test (T : Body (k+2)) :
      (∫ u, (asDifference P Q).val u ∂(mixedAreaMeasure (Fin.cons T G))) = 0 ↔ afVolume T P G = afVolume T Q G := by
    change shapeTests (k+1) (asDifference P Q) (Fin.cons T G) = 0 ↔ _
    rw [shapeTests_difference,mul_eq_zero]
    simp only [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _),false_or,sub_eq_zero]
    exact (congrArg₂ Eq (afVolume_comm P T G) (afVolume_comm Q T G)).to_iff
  rw [← FiniteMeasure.toMeasure_injective.eq_iff,FacetMatrix.SimpleFacetChart.area_eq_iff_pairings]
  exact forall_congr' test

theorem blockKernel_sub (G : Fin k → Body (k+2)) {f g : differenceSpace (k+2)} (hf : blockKernel G f)
    (hg : blockKernel G g) : blockKernel G (f-g) := by
  intro T
  change (sphereIntegralMap (mixedAreaMeasure (Fin.cons T G))) (f.val-g.val) = 0
  rw [map_sub,show sphereIntegralMap _ f.val = 0 from hf T,show sphereIntegralMap _ g.val = 0 from hg T,sub_zero]

/-- A projected representative from a null difference is centered against
its current intrinsic area. Its lift is null for every exterior test. -/
theorem selected_balanced_lift (C : Fin k → Body (k+2)) (hc : CriticalCollection C) (I : BlockIndex C)
    (M : (J : BlockIndex C) → Body (J.val.card+1)) (pos : 0 < selectedNormalization C I (blockTuple C M))
    (f : differenceSpace (k+2)) (p : differenceSpace (I.val.card+1)) (nul : blockKernel (blockTuple C M) f)
    (rep : selectedProjection C I (blockTuple C M) pos f = (LinearMap.ker (shapeTests I.val.card)).mkQ p) :
    shapeTests I.val.card p (fun _ => M I) = 0 ∧
      blockKernel (blockTuple C M) (intrinsicLift (collectionSpan C I.val) I.property.2.1 p) := by
  let G := blockTuple C M
  let A := fun _ : Fin I.val.card => M I
  have slots : testBlockTuple C I G A = G := (testBlockTuple_diagonal C hc I M (M I)).trans
    (congrArg (blockTuple C) (Function.update_eq_self I M))
  have bal := (selectedProjection_tests C I G pos f p).mp rep A
  rw [slots,nul,mul_zero] at bal
  refine ⟨bal.symm,?_⟩
  obtain ⟨U,W,pair⟩ := p.property
  have usePair : p=asDifference U W := Subtype.ext pair
  rw [usePair,shapeTests_difference] at bal
  have intr := sub_eq_zero.mp ((mul_eq_zero.mp bal.symm).resolve_left (by positivity))
  rw [usePair,intrinsicLift_difference]
  intro X
  apply (selected_area_functional C I.val I.property.2.1 G X A (fun _ => 0) ?_ U W).mpr (congrArg (·*_) intr)
  intro j
  change G _ = I.embed (M I) + 0
  rw [add_zero]
  exact blockTuple_on C hc M I _ (I.val.orderEmbOfFin_mem rfl j)

/-- Subtract the selected projected representative and replace its block by
a circumscribed polytope. The new ambient difference remains exactly null. -/
theorem selected_residual_contact (C : Fin k → Body (k+2)) (hc : CriticalCollection C) (I : BlockIndex C)
    (M : (J : BlockIndex C) → Body (J.val.card+1)) (full : ∀ J, (0 : Space (J.val.card+1)) ∈ interior (M J : Set _))
    (N : Body (I.val.card+1)) (fullN : (0 : Space (I.val.card+1)) ∈ interior (N : Set _))
    (sub : (mixedAreaMeasure (fun _ : Fin I.val.card => N)).toMeasure.support ⊆ (mixedAreaMeasure (fun _ : Fin I.val.card => M I)).toMeasure.support)
    (pos : 0 < selectedNormalization C I (blockTuple C M)) (f : differenceSpace (k+2)) (p : differenceSpace (I.val.card+1))
    (nul : blockKernel (blockTuple C M) f)
    (rep : selectedProjection C I (blockTuple C M) pos f = (LinearMap.ker (shapeTests I.val.card)).mkQ p) :
    blockKernel (blockTuple C (Function.update M I N)) (f-intrinsicLift (collectionSpan C I.val) I.property.2.1 p) := by
  let g := f-intrinsicLift (collectionSpan C I.val) I.property.2.1 p
  have orig : blockKernel (blockTuple C M) g := blockKernel_sub _ nul (selected_balanced_lift C hc I M pos f p nul rep).2
  have zero : selectedProjection C I (blockTuple C M) pos g = 0 := by
    dsimp only [g]
    rw [map_sub,rep,selectedProjection_retract,sub_self]
  obtain ⟨U,W,rel⟩ := g.property
  have e : g=asDifference U W := Subtype.ext rel
  change blockKernel _ g
  rw [e,blockKernel_asDifference] at orig ⊢
  exact selected_block_contact C hc I M full N fullN sub U W pos (e ▸ zero) orig

end AFEquality.SubspaceProduct
