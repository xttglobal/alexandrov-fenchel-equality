/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.IndexedResidual
import AFEquality.IndexedBlockContact
import AFEquality.BlockProjectionSupport
import AFEquality.BlockPresentationIntegrals

/-! Canonical projected representatives and subtraction of all projected components
for block tuples in the original indexing. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {k : ℕ}

abbrev selectedBlockLift {C : Fin k → Body (k+2)} (I : BlockIndex C) :=
  intrinsicLift (collectionSpan C I.val) I.property.2.1

private theorem reordered_supported {n q d : ℕ} (count : n=q+d) (hd : 0 < d)
    (S : Submodule ℝ (Space (n+1))) (s : Module.finrank ℝ S=d+1) (c : Module.finrank ℝ Sᗮ=q)
    (B : Fin q → Body (n+1)) (pos : 0 < exteriorNormalization S c B)
    (A : Fin d → Body (d+1)) (span : spanningSpherical (mixedAreaMeasure A).toMeasure)
    (D : Fin n → Body (n+1)) (ord : (List.ofFn D).Perm (List.ofFn B ++ List.ofFn (includeBody S s ∘ A)))
    (f g : differenceSpace (n+1)) (p w : differenceSpace (d+1))
    (fp : reorderedProjection count S s c B pos f = (LinearMap.ker (shapeTests d)).mkQ p)
    (gw : reorderedProjection count S s c B pos g = (LinearMap.ker (shapeTests d)).mkQ w)
    (agree : ∀ u ∈ (mixedAreaMeasure D).toMeasure.support, f.val u = g.val u) :
    ∃ v : Space (n+1), ∀ u ∈ (mixedAreaMeasure D).toMeasure.support,
      (intrinsicLift S s p).val u - (intrinsicLift S s w).val u = ⟪u.val,v⟫ := by
  subst n
  cases d with
  | zero => omega
  | succ m =>
    have area := mixedArea_list_perm D (Fin.append B (includeBody S s ∘ A))
      (by simpa only [List.ofFn_fin_append] using ord)
    rw [area] at agree ⊢
    obtain ⟨v,hv⟩ := projected_components_agree S s c B A span pos f g p w fp gw agree
    exact ⟨includeCoordinates S s v,lift_linear_on_block_support S s c B pos A p w v hv⟩

private theorem diagonal_test (C : Fin k → Body (k+2)) (hc : CriticalCollection C)
    (M : (I : BlockIndex C) → Body (I.val.card+1)) (I : BlockIndex C) :
    testBlockTuple C I (blockTuple C M) (fun _ => M I) = blockTuple C M := by
  rw [testBlockTuple_diagonal C hc,Function.update_eq_self]

/-- Balanced intrinsic differences annihilate every free-slot test of a tuple
whose entries on their block are the indicated translates (here the translation is zero). -/
private theorem lift_test_zero (C : Fin k → Body (k+2)) (J : BlockIndex C)
    (G : Fin k → Body (k+2)) (A : Body (J.val.card+1))
    (slots : ∀ j ∈ J.val, G j = J.embed A) (p : differenceSpace (J.val.card+1))
    (bal : shapeTests J.val.card p (fun _ => A) = 0) (X : Body (k+2)) :
    shapeTests (k+1) (selectedBlockLift J p) (Fin.cons X G) = 0 := by
  obtain ⟨U,V,e⟩ := p.property
  have eq : p = asDifference U V := Subtype.ext e
  rw [eq,shapeTests_difference] at bal
  have v := sub_eq_zero.mp ((mul_eq_zero.mp bal).resolve_left (by positivity))
  rw [eq,selectedBlockLift,intrinsicLift_difference]
  apply (selected_area_functional C J.val J.property.2.1 G X (fun _ => A) (fun _ => 0)
    (fun j => by change G _ = J.embed A + 0; rw [add_zero,slots _ (J.val.orderEmbOfFin_mem rfl j)]) U V).mpr
  exact congrArg (· * _) v

/-- Testing the lift sum on one block recovers exactly that summand in the quotient. -/
theorem selectedProjection_blockTuple_sum (C : Fin k → Body (k+2)) (hc : CriticalCollection C)
    (M : (I : BlockIndex C) → Body (I.val.card+1)) (I : BlockIndex C)
    (pos : 0 < selectedNormalization C I (blockTuple C M))
    (p : (J : BlockIndex C) → differenceSpace (J.val.card+1))
    (bal : ∀ J, shapeTests J.val.card (p J) (fun _ => M J)=0) :
    selectedProjection C I (blockTuple C M) pos (∑ J, selectedBlockLift J (p J)) =
      (LinearMap.ker (shapeTests I.val.card)).mkQ (p I) := by
  classical
  rw [map_sum,Finset.sum_eq_single I]
  · exact selectedProjection_retract C I _ pos (p I)
  · intro J _ ne
    rw [← (LinearMap.ker (shapeTests I.val.card)).mkQ.map_zero]
    apply (selectedProjection_tests ..).mpr
    intro A
    have disj := maximalCriticalSets_disjoint hc J.property I.property (fun e => ne (Subtype.ext e))
    have zero := lift_test_zero C J (testBlockTuple C I (blockTuple C M) A) (M J)
      (fun j hj => by rw [testBlockTuple,dif_neg (Finset.disjoint_left.mp disj hj),blockTuple_on C hc M J j hj])
      (p J) (bal J) (ballBody _)
    change _ * shapeTests (k+1) (selectedBlockLift J (p J)) (Fin.cons (ballBody _) (testBlockTuple C I (blockTuple C M) A)) = _
    rw [zero,mul_zero,map_zero]; rfl
  · simp

/-- The first subtraction in the rough-block reduction. Every projected
class of the residual vanishes and every original free-slot pairing is
still zero. -/
theorem blockTuple_projection_residual (C : Fin k → Body (k+2)) (hc : CriticalCollection C)
    (M : (I : BlockIndex C) → Body (I.val.card+1)) (f : differenceSpace (k+2))
    (pos : ∀ I, 0 < selectedNormalization C I (blockTuple C M))
    (p : (I : BlockIndex C) → differenceSpace (I.val.card+1))
    (rep : ∀ I, selectedProjection C I (blockTuple C M) (pos I) f =
      (LinearMap.ker (shapeTests I.val.card)).mkQ (p I))
    (null : blockKernel (blockTuple C M) f) :
    let v := f - ∑ I, selectedBlockLift I (p I)
    (∀ I, selectedProjection C I (blockTuple C M) (pos I) v = 0) ∧
      blockKernel (blockTuple C M) v := by
  classical
  dsimp only
  have bal I := (selected_balanced_lift C hc I M (pos I) f (p I) null (rep I)).1
  constructor
  · intro I
    rw [map_sub,rep,selectedProjection_blockTuple_sum C hc M I (pos I) p bal,sub_self]
  · intro X
    change shapeTests (k+1) (f - ∑ I, selectedBlockLift I (p I)) (Fin.cons X (blockTuple C M)) = 0
    rw [map_sub,map_sum,Pi.sub_apply,Finset.sum_apply,show shapeTests (k+1) f _ = 0 from null X]
    simp only [fun I => lift_test_zero C I _ (M I) (blockTuple_on C hc M I) (p I) (bal I) X,
      Finset.sum_const_zero,sub_zero]

private theorem inclusion_congr {n d : ℕ} {S T : Submodule ℝ (Space n)} (eq : S=T)
    (s : Module.finrank ℝ S=d) (t : Module.finrank ℝ T=d) : includeBody S s = includeBody T t := by
  subst T; rfl

private theorem orthogonal_congr {n d : ℕ} {S T : Submodule ℝ (Space n)} (eq : S=T)
    (s : Module.finrank ℝ S=d) (t : Module.finrank ℝ T=d) : orthogonalBody S s = orthogonalBody T t := by
  subst T; rfl

private theorem sum_at_direction {n : ℕ} {ι : Type*} [Fintype ι] (z : Sphere n) (a : ι → differenceSpace n) :
    (∑ i, a i).val z = ∑ i, (a i).val z :=
  map_sum ((ContinuousMap.evalCLM ℝ z).toLinearMap.comp (differenceSpace n).subtype) _ _

private theorem linear_at_direction {n : ℕ} (s : Space n) (z : Sphere n) :
    (asDifference (pointBody s) 0).val z = ⟪z.val,s⟫ := by
  change h (pointBody s) z.val - h 0 z.val = _
  rw [h_point,h_zero,sub_zero]

private def originalBlockEquiv (C G : Fin k → Body (k+2))
    (blocks : ∀ J, MaximalCriticalSet G J ↔ MaximalCriticalSet C J) : BlockIndex C ≃ BlockIndex G where
  toFun I := ⟨I.val,(blocks I.val).mpr I.property⟩
  invFun J := ⟨J.val,(blocks J.val).mp J.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem diagonal_references (C G : Fin k → Body (k+2))
    (I : BlockIndex C) (maxi : MaximalCriticalSet G I.val) (M : Body (I.val.card+1))
    (sp : collectionSpan G I.val = collectionSpan C I.val)
    (slots : ∀ i ∈ I.val, G i = I.embed M) :
    BlockIndex.references (C:=G) ⟨I.val,maxi⟩ = (fun _ : Fin I.val.card => M) := by
  funext j
  change orthogonalBody (collectionSpan G I.val) _ (G (I.val.orderEmbOfFin rfl j)) = M
  rw [orthogonal_congr sp _ I.property.2.1,slots _ (I.val.orderEmbOfFin_mem rfl j)]
  exact project_includeBody _ _ _

private theorem geometric_component_eval (C G : Fin k → Body (k+2)) (I : BlockIndex C)
    (maxi : MaximalCriticalSet G I.val) (sp : collectionSpan G I.val = collectionSpan C I.val)
    (b : BalancedBlock (⟨I.val,maxi⟩ : BlockIndex G)) (z : Sphere (k+2)) :
    b.eval z.val = (selectedBlockLift I (asDifference b.P b.Q)).val z := by
  rw [selectedBlockLift,intrinsicLift_difference]
  have emb : BlockIndex.embed (C:=G) ⟨I.val,maxi⟩ = I.embed := inclusion_congr sp _ _
  change h (BlockIndex.embed (C:=G) ⟨I.val,maxi⟩ b.P) z.val - h (BlockIndex.embed (C:=G) ⟨I.val,maxi⟩ b.Q) z.val =
    h (I.embed b.P) z.val - h (I.embed b.Q) z.val
  rw [emb]

private theorem diagonal_balance_span (C G : Fin k → Body (k+2)) (hc : CriticalCollection G)
    (I : BlockIndex C) (maxi : MaximalCriticalSet G I.val) (M : Body (I.val.card+1))
    (sp : collectionSpan G I.val = collectionSpan C I.val) (slots : ∀ i ∈ I.val, G i = I.embed M)
    (b : BalancedBlock (⟨I.val,maxi⟩ : BlockIndex G)) :
    shapeTests I.val.card (asDifference b.P b.Q) (fun _ => M) = 0 ∧
    spanningSpherical (mixedAreaMeasure (fun _ : Fin I.val.card => M)).toMeasure := by
  let J : BlockIndex G := ⟨I.val,maxi⟩
  have ref : J.references = (fun _ : Fin I.val.card => M) := diagonal_references C G I maxi M sp slots
  have h : mixedVolume (Fin.cons b.P J.references) = mixedVolume (Fin.cons b.Q J.references) := b.balance
  have span : spanningSpherical (mixedAreaMeasure J.references).toMeasure :=
    (critical_block_nondegeneracy G I.val hc maxi.2.1).2
  rw [ref] at h span
  exact ⟨(shapeTests_difference b.P b.Q (fun _ => M)).trans (by rw [h,sub_self,mul_zero]),span⟩

private def geometricCoefficient (C G : Fin k → Body (k+2))
    (blocks : ∀ J, MaximalCriticalSet G J ↔ MaximalCriticalSet C J)
    (b : (J : BlockIndex G) → BalancedBlock J) (I : BlockIndex C) : differenceSpace (I.val.card+1) :=
  let J : BlockIndex G := ⟨I.val,(blocks I.val).mpr I.property⟩
  asDifference (b J).P (b J).Q

private theorem coefficient_balance_span (C G : Fin k → Body (k+2)) (hc : CriticalCollection G)
    (blocks : ∀ J, MaximalCriticalSet G J ↔ MaximalCriticalSet C J) (I : BlockIndex C)
    (sp : collectionSpan G I.val = collectionSpan C I.val) (M : Body (I.val.card+1))
    (slots : ∀ j ∈ I.val, G j = I.embed M) (b : (J : BlockIndex G) → BalancedBlock J) :
    shapeTests I.val.card (geometricCoefficient C G blocks b I) (fun _ => M) = 0 ∧
      spanningSpherical (mixedAreaMeasure (fun _ : Fin I.val.card => M)).toMeasure :=
  diagonal_balance_span C G hc I ((blocks I.val).mpr I.property) M sp slots
    (b ⟨I.val,(blocks I.val).mpr I.property⟩)

private theorem coefficient_sum (C G : Fin k → Body (k+2))
    (blocks : ∀ J, MaximalCriticalSet G J ↔ MaximalCriticalSet C J)
    (sp : ∀ I : BlockIndex C, collectionSpan G I.val = collectionSpan C I.val)
    (b : (J : BlockIndex G) → BalancedBlock J) (z : Sphere (k+2)) :
    ∑ J, (b J).eval z.val = ∑ I, (selectedBlockLift I (geometricCoefficient C G blocks b I)).val z := by
  let e := originalBlockEquiv C G blocks
  rw [← e.sum_comp (fun J => (b J).eval z.val)]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  exact geometric_component_eval C G I ((blocks I.val).mpr I.property) (sp I)
    (b ⟨I.val,(blocks I.val).mpr I.property⟩) z

/-- Recover the geometric components in the original block numbering. -/
private theorem geometric_components (C G : Fin k → Body (k+2)) (hc : CriticalCollection G)
    (blocks : ∀ J, MaximalCriticalSet G J ↔ MaximalCriticalSet C J)
    (sp : ∀ I : BlockIndex C, collectionSpan G I.val = collectionSpan C I.val)
    (M : (I : BlockIndex C) → Body (I.val.card+1)) (slots : ∀ (I : BlockIndex C) j, j ∈ I.val → G j = I.embed (M I))
    (P Q : Body (k+2)) (dec : SignedBlockDecomposition G P Q) :
    ∃ (s : Space (k+2)) (w : (I : BlockIndex C) → differenceSpace (I.val.card+1)),
      (∀ I, shapeTests I.val.card (w I) (fun _ => M I) = 0) ∧
      (∀ I : BlockIndex C, spanningSpherical (mixedAreaMeasure (fun _ : Fin I.val.card => M I)).toMeasure) ∧
      ∀ z ∈ (mixedAreaMeasure (Fin.cons (ballBody _) G)).toMeasure.support,
        (asDifference P Q).val z = ⟪z.val,s⟫ + ∑ I, (selectedBlockLift I (w I)).val z := by
  obtain ⟨s,b,hb⟩ := dec
  refine ⟨s,geometricCoefficient C G blocks b,fun I => ?_,fun I => ?_,fun z hz => ?_⟩
  · exact (coefficient_balance_span C G hc blocks I (sp I) (M I) (slots I) b).1
  · exact (coefficient_balance_span C G hc blocks I (sp I) (M I) (slots I) b).2
  · exact (hb z hz).trans (congrArg (⟪z.val,s⟫ + ·) (coefficient_sum C G blocks sp b z))

/-- In a geometric decomposition on the mixed ball-area support,
any representatives of the normalized projected classes give the same
decomposition up to one ambient translation. -/
theorem canonical_blockTuple_of_signed (C : Fin k → Body (k+2)) (hc : CriticalCollection C)
    (M : (I : BlockIndex C) → Body (I.val.card+1))
    (full : ∀ I, (interior (M I : Set (Space (I.val.card+1)))).Nonempty)
    (P Q : Body (k+2)) (dec : SignedBlockDecomposition (blockTuple C M) P Q)
    (pos : ∀ I, 0 < selectedNormalization C I (blockTuple C M))
    (p : (I : BlockIndex C) → differenceSpace (I.val.card+1))
    (rep : ∀ I, selectedProjection C I (blockTuple C M) (pos I) (asDifference P Q) =
      (LinearMap.ker (shapeTests I.val.card)).mkQ (p I)) :
    ∃ s : Space (k+2), ∀ z ∈ (mixedAreaMeasure (Fin.cons (ballBody _) (blockTuple C M))).toMeasure.support,
      (asDifference P Q).val z = ⟪z.val,s⟫ + ∑ I, (selectedBlockLift I (p I)).val z := by
  classical
  let G := blockTuple C M
  let D : Fin (k+1) → Body (k+2) := Fin.cons (ballBody _) G
  obtain ⟨cg,blocks,sp⟩ := full_blockTuple_critical C hc M full
  obtain ⟨t,w,bal,span,geom⟩ := geometric_components C G cg blocks sp M (blockTuple_on C hc M) P Q dec
  let ℓ := asDifference (pointBody t) 0
  let g := ℓ + ∑ I, selectedBlockLift I (w I)
  have agree (z) (hz : z ∈ (mixedAreaMeasure D).toMeasure.support) : (asDifference P Q).val z = g.val z := by
    change _ = ℓ.val z + (∑ I, selectedBlockLift I (w I)).val z
    rw [sum_at_direction,linear_at_direction]
    exact geom z hz
  have component (I : BlockIndex C) : ∃ v : Space (k+2), ∀ z ∈ (mixedAreaMeasure D).toMeasure.support,
      (selectedBlockLift I (p I)).val z - (selectedBlockLift I (w I)).val z = ⟪z.val,v⟫ := by
    have kill : selectedProjection C I G (pos I) ℓ = 0 := by
      rw [← (LinearMap.ker (shapeTests I.val.card)).mkQ.map_zero]
      apply (selectedProjection_tests C I G (pos I) ℓ 0).mpr
      intro A
      simp only [ℓ,linear_at_direction,map_zero,Pi.zero_apply]
      rw [mixedArea_centered (Fin.cons (ballBody _) (testBlockTuple C I G A)) t,mul_zero]
    have gw : selectedProjection C I G (pos I) g = (LinearMap.ker (shapeTests I.val.card)).mkQ (w I) := by
      rw [show g = ℓ + ∑ J, selectedBlockLift J (w J) from rfl,map_add,kill,zero_add]
      exact selectedProjection_blockTuple_sum C hc M I (pos I) w bal
    apply reordered_supported _ (Finset.card_pos.mpr I.property.1) _ I.property.2.1
      (critical_complement_dimension C I.val I.property.2.1) (exteriorSlots I.val G) (pos I)
      (fun _ => M I) (span I) D _ (asDifference P Q) g (p I) (w I) (rep I) gw agree
    have ord := (testBlockTuple_order C I G (fun _ => M I)).cons (ballBody (k+2))
    rw [show testBlockTuple C I G (fun _ => M I) = G from diagonal_test C hc M I] at ord
    simpa only [D,exteriorSlots,List.ofFn_cons,List.cons_append,BlockIndex.embed,Function.comp_def] using ord
  choose v hv using component
  refine ⟨t - ∑ I, v I,fun z hz => ?_⟩
  rw [geom z hz,inner_sub_right,inner_sum]
  have hsum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun I _ => hv I z hz)
  rw [Finset.sum_sub_distrib] at hsum
  linarith

/-- The residual used for the polytopal approximants in the rough-block reduction
is linear on the ball-area support. -/
theorem canonical_residual_linear_on_blockTuple (C : Fin k → Body (k+2)) (hc : CriticalCollection C)
    (M : (I : BlockIndex C) → Body (I.val.card+1))
    (full : ∀ I, (interior (M I : Set (Space (I.val.card+1)))).Nonempty)
    (pos : ∀ I, 0 < selectedNormalization C I (blockTuple C M))
    (f : differenceSpace (k+2)) (P Q : Body (k+2)) (pair : f = asDifference P Q)
    (dec : SignedBlockDecomposition (blockTuple C M) P Q) :
    ∃ s : Space (k+2), ∀ z ∈ (mixedAreaMeasure (Fin.cons (ballBody _) (blockTuple C M))).toMeasure.support,
      (f - ∑ I, selectedBlockLift I (selectedComponent C I (blockTuple C M) (pos I) f)).val z = ⟪z.val,s⟫ := by
  subst f
  let p I := selectedComponent C I (blockTuple C M) (pos I) (asDifference P Q)
  obtain ⟨s,eq⟩ := canonical_blockTuple_of_signed C hc M full P Q dec pos p (fun I => (selectedComponent_class ..).symm)
  refine ⟨s,fun z hz => ?_⟩
  change (asDifference P Q).val z - (∑ I, selectedBlockLift I (p I)).val z = _
  rw [eq z hz,sum_at_direction,add_sub_cancel_right]

/-- Transfer linearity of the initial residual through compression to the original
geometric decomposition. Both the free-slot area measures and the intrinsic
diagonal area measures are the ones supplied by compression. -/
theorem signed_blocks_of_compressed_residual_linear (C : Fin k → Body (k+2)) (hc : CriticalCollection C)
    (M : (I : BlockIndex C) → Body (I.val.card+1))
    (areas : ∀ X, mixedAreaMeasure (Fin.cons X (blockTuple C M)) = mixedAreaMeasure (Fin.cons X C))
    (intr : ∀ I : BlockIndex C, mixedAreaMeasure (fun _ : Fin I.val.card => M I) = mixedAreaMeasure I.references)
    (P Q : Body (k+2)) (null : blockKernel C (asDifference P Q))
    (pos : ∀ I, 0 < selectedNormalization C I (blockTuple C M))
    (p : (I : BlockIndex C) → differenceSpace (I.val.card+1))
    (rep : ∀ I, selectedProjection C I (blockTuple C M) (pos I) (asDifference P Q) =
      (LinearMap.ker (shapeTests I.val.card)).mkQ (p I))
    (linear : ∃ s : Space (k+2), ∀ z ∈ (mixedAreaMeasure (Fin.cons (ballBody _) (blockTuple C M))).toMeasure.support,
      (asDifference P Q - ∑ I, selectedBlockLift I (p I)).val z = ⟪z.val,s⟫) :
    SignedBlockDecomposition C P Q := by
  classical
  have nul : blockKernel (blockTuple C M) (asDifference P Q) := fun X => by rw [areas]; exact null X
  choose U V eq using fun I => (p I).property
  have pair (I) : p I = asDifference (U I) (V I) := Subtype.ext (eq I)
  have bal (I : BlockIndex C) : mixedVolume (Fin.cons (U I) I.references) = mixedVolume (Fin.cons (V I) I.references) := by
    have mean := (selected_balanced_lift C hc I M (pos I) _ (p I) nul (rep I)).1
    change (∫ u, (p I).val u ∂(mixedAreaMeasure (fun _ : Fin I.val.card => M I))) = 0 at mean
    rw [intr I] at mean
    change shapeTests I.val.card (p I) I.references = 0 at mean
    rw [pair I,shapeTests_difference] at mean
    exact sub_eq_zero.mp ((mul_eq_zero.mp mean).resolve_left (by positivity))
  let b (I : BlockIndex C) : BalancedBlock I := ⟨U I,V I,bal I⟩
  obtain ⟨s,lin⟩ := linear
  refine ⟨s,b,fun z hz => ?_⟩
  rw [areas] at lin
  have h := lin z hz
  change (asDifference P Q).val z - (∑ I, selectedBlockLift I (p I)).val z = _ at h
  rw [sum_at_direction] at h
  change (asDifference P Q).val z = _ + _
  apply (sub_eq_iff_eq_add.mp h).trans
  congr 1
  apply Finset.sum_congr rfl
  intro I _
  rw [pair I,selectedBlockLift,intrinsicLift_difference]
  rfl

end AFEquality.SubspaceProduct

