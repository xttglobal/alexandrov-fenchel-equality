/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.IndexedBlockTuples
import AFEquality.BlockProjectionFactors
import AFEquality.BlockContact

/-! Normalized block projections for ambient tuples. The finite index
order stays fixed as each intrinsic test family is varied. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory Filter
open scoped Topology
variable {k : ℕ}

private theorem slot_count {k : ℕ} (I : Finset (Fin k)) : k+1=(Iᶜ.card+1)+I.card := by
  have e : Iᶜ.card+I.card=k := by simp
  omega

/-- Replace a chosen block by arbitrary intrinsic test bodies. -/
def testBlockTuple (C : Fin k → Body (k+2)) (I : BlockIndex C) (G : Fin k → Body (k+2))
    (A : Fin I.val.card → Body (I.val.card+1)) (j : Fin k) : Body (k+2) :=
  if h : j ∈ I.val then I.embed (A ((I.val.orderIsoOfFin rfl).symm ⟨j,h⟩)) else G j

theorem testBlockTuple_order (C : Fin k → Body (k+2)) (I : BlockIndex C) (G : Fin k → Body (k+2))
    (A : Fin I.val.card → Body (I.val.card+1)) : (List.ofFn (testBlockTuple C I G A)).Perm
      (List.ofFn (G ∘ I.valᶜ.orderEmbOfFin rfl) ++ List.ofFn (I.embed ∘ A)) := by
  let T := testBlockTuple C I G A
  have outer : T ∘ I.valᶜ.orderEmbOfFin rfl = G ∘ I.valᶜ.orderEmbOfFin rfl :=
    funext fun j => dif_neg (Finset.mem_compl.mp (I.valᶜ.orderEmbOfFin_mem _ j))
  have inner : T ∘ I.val.orderEmbOfFin rfl = I.embed ∘ A := by
    funext j
    change testBlockTuple C I G A (I.val.orderEmbOfFin rfl j)=I.embed (A j)
    rw [testBlockTuple,dif_pos (I.val.orderEmbOfFin_mem rfl j)]
    exact congrArg (fun l => I.embed (A l)) ((I.val.orderIsoOfFin rfl).symm_apply_apply j)
  simpa only [outer,inner] using partition_list T I.val

theorem testBlockTuple_diagonal (C : Fin k → Body (k+2)) (crit : CriticalCollection C)
    (I : BlockIndex C) (M : (J : BlockIndex C) → Body (J.val.card+1)) (A : Body (I.val.card+1)) :
    testBlockTuple C I (blockTuple C M) (fun _ => A) = blockTuple C (Function.update M I A) := by
  classical
  funext j
  by_cases h : j ∈ I.val
  · rw [testBlockTuple,dif_pos h,blockTuple_on C crit _ I j h,Function.update_self]
  · rw [testBlockTuple,dif_neg h]
    by_cases old : ∃ J : BlockIndex C, j ∈ J.val
    · obtain ⟨J,hj⟩ := old
      have ne : J ≠ I := fun e => h (e ▸ hj)
      rw [blockTuple_on C crit M J j hj,blockTuple_on C crit _ J j hj,Function.update_of_ne ne]
    · simp only [blockTuple,dif_neg old]

/-- Dimension-independent normalization with an arbitrary number of exterior slots. -/
def exteriorNormalization {n q : ℕ} (S : Submodule ℝ (Space (n+1))) (c : Module.finrank ℝ Sᗮ=q)
    (B : Fin q → Body (n+1)) : ℝ := (q.factorial : ℝ)*mixedVolume (orthogonalBody Sᗮ c ∘ B)

private theorem exteriorNormalization_congr {n q : ℕ} {S T : Submodule ℝ (Space (n+1))} (eq : S=T)
    (s : Module.finrank ℝ Sᗮ=q) (t : Module.finrank ℝ Tᗮ=q) (B : Fin q → Body (n+1)) :
    exteriorNormalization S s B = exteriorNormalization T t B := by subst T; rfl

def reorderedProjection {n q d : ℕ} (count : n=q+d) (S : Submodule ℝ (Space (n+1)))
    (s : Module.finrank ℝ S = d+1) (c : Module.finrank ℝ Sᗮ=q) (B : Fin q → Body (n+1))
    (gamma : 0 < exteriorNormalization S c B) : differenceSpace (n+1) →ₗ[ℝ] ShapeQuotient d := by
  subst n
  exact blockProjection S s c B gamma

/-- Tests of the projection can be read in any ordering of the slots. -/
theorem reorderedProjection_tests {n q d : ℕ} (count : n=q+d) (S : Submodule ℝ (Space (n+1)))
    (s : Module.finrank ℝ S=d+1) (c : Module.finrank ℝ Sᗮ=q) (B : Fin q → Body (n+1))
    (gamma : 0 < exteriorNormalization S c B) (T : (Fin d → Body (d+1)) → Fin n → Body (n+1))
    (ord : ∀ A, (List.ofFn (T A)).Perm (List.ofFn B ++ List.ofFn (includeBody S s ∘ A)))
    (f : differenceSpace (n+1)) (p : differenceSpace (d+1)) :
    reorderedProjection count S s c B gamma f = (LinearMap.ker (shapeTests d)).mkQ p ↔ ∀ A,
      ((n.factorial:ℝ)/((d.factorial:ℝ)*exteriorNormalization S c B))*(∫ u, f.val u ∂(mixedAreaMeasure (T A))) = shapeTests d p A := by
  subst n
  change blockProjection S s c B gamma f = _ ↔ _
  rw [blockProjection_eq_iff]
  apply forall_congr'
  intro A
  have eq := mixedArea_list_perm (T A) (Fin.append B (includeBody S s ∘ A)) (by simpa only [List.ofFn_fin_append] using ord A)
  rw [eq]
  rfl

abbrev exteriorSlots (I : Finset (Fin k)) (G : Fin k → Body (k+2)) : Fin (Iᶜ.card+1) → Body (k+2) :=
  Fin.cons (ballBody _) (G ∘ Iᶜ.orderEmbOfFin rfl)

def selectedNormalization (C : Fin k → Body (k+2)) (I : BlockIndex C) (G : Fin k → Body (k+2)) :=
  exteriorNormalization (collectionSpan C I.val) (critical_complement_dimension C I.val I.property.2.1) (exteriorSlots I.val G)

theorem selectedNormalization_positive (C : Fin k → Body (k+2)) (I : BlockIndex C) (G : Fin k → Body (k+2))
    (hc : CriticalCollection G) (rank : MaximalCriticalSet G I.val) (span : collectionSpan G I.val = collectionSpan C I.val) :
    0 < selectedNormalization C I G := by
  let F := collectionSpan G I.val
  let r := critical_complement_dimension G I.val rank.2.1
  let π := orthogonalBody Fᗮ r
  have comp : π ∘ exteriorSlots I.val G = Fin.cons (π (ballBody _)) (π ∘ G ∘ I.valᶜ.orderEmbOfFin rfl) :=
    funext fun j => Fin.cases rfl (fun _ => rfl) j
  have positive : 0 < exteriorNormalization F r (exteriorSlots I.val G) := by
    change 0 < _ * mixedVolume (π ∘ exteriorSlots I.val G)
    rw [comp]
    exact critical_block_normalization_positive G I.val hc rank.2.1
  unfold selectedNormalization
  rw [← exteriorNormalization_congr (S:=F) span r (critical_complement_dimension C I.val I.property.2.1) (exteriorSlots I.val G)]
  exact positive

def selectedProjection (C : Fin k → Body (k+2)) (I : BlockIndex C) (G : Fin k → Body (k+2)) (pos : 0 < selectedNormalization C I G) :
    differenceSpace (k+2) →ₗ[ℝ] ShapeQuotient I.val.card :=
  reorderedProjection (slot_count I.val) (collectionSpan C I.val) I.property.2.1
    (critical_complement_dimension C I.val I.property.2.1) (exteriorSlots I.val G) pos

theorem selectedProjection_tests (C : Fin k → Body (k+2)) (I : BlockIndex C) (G : Fin k → Body (k+2))
    (pos : 0 < selectedNormalization C I G) (f : differenceSpace (k+2)) (p : differenceSpace (I.val.card+1)) :
    selectedProjection C I G pos f = (LinearMap.ker (shapeTests I.val.card)).mkQ p ↔ ∀ A,
      (((k+1).factorial:ℝ)/((I.val.card.factorial:ℝ)*selectedNormalization C I G)) *
        (∫ u, f.val u ∂(mixedAreaMeasure (Fin.cons (ballBody _) (testBlockTuple C I G A)))) = shapeTests I.val.card p A := by
  apply reorderedProjection_tests
  intro A
  simpa only [exteriorSlots,List.ofFn_cons,List.cons_append,BlockIndex.embed] using (testBlockTuple_order C I G A).cons (ballBody _)

theorem primitive_of_selectedProjection_zero (C : Fin k → Body (k+2)) (I : BlockIndex C) (G : Fin k → Body (k+2))
    (pos : 0 < selectedNormalization C I G) (P Q : Body (k+2))
    (zero : selectedProjection C I G pos (asDifference P Q) = 0) : ∀ A,
      afVolume P (ballBody _) (testBlockTuple C I G A) = afVolume Q (ballBody _) (testBlockTuple C I G A) := by
  rw [← (LinearMap.ker (shapeTests I.val.card)).mkQ.map_zero] at zero
  intro A
  have e := (selectedProjection_tests C I G pos (asDifference P Q) 0).mp zero A
  rw [map_zero] at e
  change _ * (shapeTests (k+1) (asDifference P Q) _) = 0 at e
  rw [shapeTests_difference] at e
  have fac : ((k+1).factorial:ℝ)/((I.val.card.factorial:ℝ)*selectedNormalization C I G) ≠ 0 :=
    (div_pos (by positivity) (mul_pos (by positivity) pos)).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left fac)).resolve_left (by positivity))

private theorem reorderedProjection_retract {n q d : ℕ} (count : n=q+d) (S : Submodule ℝ (Space (n+1)))
    (s : Module.finrank ℝ S = d+1) (c : Module.finrank ℝ Sᗮ=q) (B : Fin q → Body (n+1))
    (gamma : 0 < exteriorNormalization S c B) (p : differenceSpace (d+1)) :
    reorderedProjection count S s c B gamma (intrinsicLift S s p) = (LinearMap.ker (shapeTests d)).mkQ p := by
  subst n
  exact projection_lift_self S s c B gamma p

theorem selectedProjection_retract (C : Fin k → Body (k+2)) (I : BlockIndex C) (G : Fin k → Body (k+2))
    (pos : 0 < selectedNormalization C I G) (p : differenceSpace (I.val.card+1)) :
    selectedProjection C I G pos (intrinsicLift (collectionSpan C I.val) I.property.2.1 p) =
      (LinearMap.ker (shapeTests I.val.card)).mkQ p :=
  reorderedProjection_retract (slot_count I.val) _ _ _ _ pos p

end AFEquality.SubspaceProduct
