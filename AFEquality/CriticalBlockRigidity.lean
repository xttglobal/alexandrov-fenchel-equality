/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CriticalSliceAssembly
import AFEquality.BlockPermutations
import AFEquality.OneSlotExtension
import AFEquality.SubcriticalClassification

/-! The critical polytopal equality theorem in arbitrary dimension. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory FacetMatrix.SimpleFacetChart
open scoped RealInnerProductSpace
variable {k : ℕ}

private theorem signed_blocks_for_head (H : Body (k+3)) (D : Fin k → Body (k+3)) (pH : IsPolytope H) (pD : ∀ j, IsPolytope (D j))
    (hc : CriticalCollection (Fin.cons H D)) (G : BlockIndex (Fin.cons H D)) (head : 0 ∈ G.val)
    (P Q : Body (k+3)) (nul : ∀ T, afVolume T P (Fin.cons H D)=afVolume T Q (Fin.cons H D))
    (ind : ∀ E : Fin k → Body (k+2), CriticalCollection E → (∀ j, IsPolytope (E j)) → ∀ U V : Body (k+2),
      (mixedAreaMeasure (Fin.cons U E)).toMeasure=(mixedAreaMeasure (Fin.cons V E)).toMeasure → SignedBlockDecomposition E U V) :
    SignedBlockDecomposition (Fin.cons H D) P Q := by
  obtain ⟨X,Y,_,_,pair,trace,dom⟩ := polytopal_one_slot_extension H D pH pD hc P Q nul
  let S := (affineSpan ℝ (H : Set (Space (k+3)))).direction
  have localRep : ∀ᵐ v : Metric.sphere (0:S) 1 ∂(volume : Measure S).toSphere, ∃ (s : Space (k+3)) (g : (I : BlockIndex (Fin.cons H D)) → BalancedBlock I),
      ∀ z ∈ (quadraticArea D (segmentBody 0 (ambientUnit S v).val) (ballBody _)).support,
        h X z.val-h Y z.val=⟪z.val,s⟫+∑ I, (g I).eval z.val := by
    filter_upwards [ae_generic_for_tail H D] with v good
    let u := ambientUnit S v
    exact critical_slice_transfer H D hc G head u v.val.property good X Y pair dom
      (ind (projectedTail D u) (hc.generic_project_tail u good) (fun j => isPolytope_linearImage _ (pD j)))
  have btest := pair (ballBody _)
  rw [afVolume_comm _ X,afVolume_comm _ Y] at btest
  obtain ⟨s,g,on⟩ := assemble_critical_slices H D pH pD hc G head X Y btest localRep
  exact ⟨s,g,fun z hz => (show h X z.val-h Y z.val=h P z.val-h Q z.val from trace hz).symm.trans (on z hz)⟩

theorem critical_polytopal_null_signed_blocks (k : ℕ) (C : Fin k → Body (k+2)) (hc : CriticalCollection C)
    (pc : ∀ j, IsPolytope (C j)) (X Y : Body (k+2))
    (null : (mixedAreaMeasure (Fin.cons X C)).toMeasure=(mixedAreaMeasure (Fin.cons Y C)).toMeasure) :
    SignedBlockDecomposition C X Y := by
  classical
  induction k with
  | zero =>
    have sc : SupercriticalCollection C := fun _ ne => Fin.elim0 ne.choose
    obtain ⟨s,eq⟩ := supercritical_polytopal_null_translate 0 C pc sc X Y null
    exact signed_blocks_of_supported_translate C X Y s eq
  | succ k ih =>
    by_cases sc : SupercriticalCollection C
    · obtain ⟨s,eq⟩ := supercritical_polytopal_null_translate _ C pc sc X Y null
      exact signed_blocks_of_supported_translate C X Y s eq
    have ex : ∃ I : Finset (Fin (k+1)), I.Nonempty ∧ collectionRank C I=I.card+1 := by
      by_contra! all
      apply sc
      intro I hi
      have ne := all I hi
      have low := hc I hi
      omega
    obtain ⟨I,ne,tight⟩ := ex
    obtain ⟨J,_,max⟩ := exists_maximalCriticalSet ne tight
    obtain ⟨j,hj⟩ := max.1
    let e := Equiv.swap (0 : Fin (k+1)) j
    let K := C∘e
    let G' := (blockPermutation C e).symm ⟨J,max⟩
    have head : 0 ∈ G'.val := by
      change 0 ∈ J.map e.symm.toEmbedding
      exact Finset.mem_map.mpr ⟨j,hj,by simp [e]⟩
    let H := K 0
    let D := Fin.tail K
    have family : Fin.cons H D=K := Fin.cons_self_tail K
    have critical := critical_permute C e hc
    have tests := (area_eq_iff_pairings X Y C).mp null
    have zero (T) : afVolume T X K=afVolume T Y K := by simpa only [K,afVolume_permute_refs] using tests T
    apply signed_decomposition_permute C hc e X Y
    have all (K' : Fin (k+1) → Body (k+3)) (eq : Fin.cons H D=K') (crit : CriticalCollection K')
        (G : BlockIndex K') (has : 0 ∈ G.val) (null : ∀ T, afVolume T X K'=afVolume T Y K') : SignedBlockDecomposition K' X Y := by
      subst K'
      exact signed_blocks_for_head H D (pc (e 0)) (fun i => pc (e i.succ)) crit G has X Y null ih
    exact all K family critical G' head zero

/-- Two free-slot area measures coincide exactly for a translate plus one
intrinsically balanced difference on each maximal critical subspace, on
the canonical ball support. -/
theorem critical_polytopal_area_iff_signed_blocks (C : Fin k → Body (k+2)) (hc : CriticalCollection C)
    (pc : ∀ j, IsPolytope (C j)) (X Y : Body (k+2)) :
    (mixedAreaMeasure (Fin.cons X C)).toMeasure=(mixedAreaMeasure (Fin.cons Y C)).toMeasure ↔ SignedBlockDecomposition C X Y :=
  ⟨critical_polytopal_null_signed_blocks k C hc pc X Y,area_eq_of_signed_blocks C X Y⟩

theorem critical_polytopal_equality_iff_intrinsic (C : Fin k → Body (k+2)) (hc : CriticalCollection C)
    (pc : ∀ j, IsPolytope (C j)) (X Y : Body (k+2)) (pos : 0 < afVolume X Y C) :
    AFEqualityCase X Y C ↔ IntrinsicDecomposition C X Y (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support := by
  refine ⟨fun he => ?_,fun dec => supported_decomposition_implies_equality C (equalityOn_of_intrinsicDecomposition C X Y _ dec)⟩
  obtain ⟨a,ha,eq⟩ := area_eq_after_dilation C X Y pos he
  exact intrinsicDecomposition_of_signed_blocks C X Y ha (critical_polytopal_null_signed_blocks k C hc pc X (a • Y) eq)

/-- All polytopal reference tuples, including subcritical tuples, satisfy
the supported classification whenever the free-slot pairing is positive. -/
theorem polytopal_supported_classification (C : Fin k → Body (k+2)) (pc : ∀ j, IsPolytope (C j))
    (X Y : Body (k+2)) (pos : 0 < afVolume X Y C) :
    AFEqualityCase X Y C ↔ EqualityOn C X Y (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support := by
  refine ⟨fun equality => ?_,supported_decomposition_implies_equality C⟩
  have essential := essentialCollection_tail Y C (essentialCollection_tail X (Fin.cons Y C)
    (essentialCollection_of_mixedVolume_pos _ pos))
  obtain ⟨I,d,_,_,critical⟩ := exists_critical_orthogonal_factor C essential
  let S := (collectionSpan C I)ᗮ
  let c := pairing_complement_dimension C I d
  let π := orthogonalBody S c
  let E := π ∘ C ∘ Iᶜ.orderEmbOfFin rfl
  have small := (afEqualityCase_projected_iff C I d essential X Y).mp equality
  have scale := afVolume_rank_equal_product C I d X Y
  have hk := I.card_le_univ.trans_eq (Fintype.card_fin k)
  have weight : 0 < (((k+2).choose I.card:ℕ):ℝ) := by exact_mod_cast Nat.choose_pos (show I.card ≤ k+2 by omega)
  have positive := mul_pos weight pos
  dsimp only at scale
  rw [scale] at positive
  have pp : 0 < afVolume (π X) (π Y) E := pos_of_mul_pos_right positive (intrinsic_mixedVolume_pos C I d essential).le
  have poly (j) : IsPolytope (E j) := isPolytope_linearImage _ (pc _)
  exact equalityOn_lifts C I d essential X Y (equalityOn_of_intrinsicDecomposition E (π X) (π Y) _
    ((critical_polytopal_equality_iff_intrinsic E critical poly (π X) (π Y) pp).mp small))

end AFEquality.SubspaceProduct
