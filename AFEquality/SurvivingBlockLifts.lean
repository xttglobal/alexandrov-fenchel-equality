/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SurvivingBlockEquivalence
import AFEquality.BlockPermutations
import AFEquality.BlockPresentationIntegrals

/-! Lifting the balanced support functions of a projected critical
family to the original maximal subspaces. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory FacetMatrix.SimpleFacetChart
variable {k n r : ℕ}

private theorem balance_selected_tail (H : Body (k+3)) (D : Fin k → Body (k+3)) (J : Finset (Fin k))
    (d : collectionRank D J=J.card+1) (M N : Body (J.card+1))
    (balance : mixedVolume (Fin.cons M (orthogonalBody (collectionSpan D J) d ∘ D ∘ J.orderEmbOfFin rfl))=
      mixedVolume (Fin.cons N (orthogonalBody (collectionSpan D J) d ∘ D ∘ J.orderEmbOfFin rfl))) (T : Body (k+3)) :
    afVolume (includeBody (collectionSpan D J) d M) T (Fin.cons H D) =
      afVolume (includeBody (collectionSpan D J) d N) T (Fin.cons H D) := by
  let S := collectionSpan D J
  let A := orthogonalBody S d ∘ D ∘ J.orderEmbOfFin rfl
  let R : Fin (Jᶜ.card+2) → Body (k+3) := Fin.cons T (Fin.cons H (D ∘ Jᶜ.orderEmbOfFin rfl))
  have card : Jᶜ.card+J.card=k := by simp
  have comp : Module.finrank ℝ Sᗮ = Jᶜ.card+2 := by
    apply Submodule.finrank_add_finrank_orthogonal'
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    change collectionRank D J+_=_
    omega
  have inside (j : Fin J.card) : (affineSpan ℝ (D (J.orderEmbOfFin rfl j) : Set (Space (k+3)))).direction ≤ S :=
    Finset.le_sup (f:=fun i => (affineSpan ℝ (D i : Set (Space (k+3)))).direction) (J.orderEmbOfFin_mem _ j)
  choose v hv using fun j => translated_include_projection S d (D (J.orderEmbOfFin rfl j)) (inside j)
  have slots : D ∘ J.orderEmbOfFin rfl=fun j => includeBody S d (A j)+pointBody (v j) := funext hv
  have perm := ((partition_list D J).cons H).cons T
  rw [slots] at perm
  have id := (reordered_block_equal_integrals_iff (q:=Jᶜ.card+2) (d:=J.card) (by omega : k+2=Jᶜ.card+2+J.card)
    S d comp (Fin.cons T (Fin.cons H D)) R A v
    (by simpa only [R,List.ofFn_cons,List.cons_append] using perm) M N).mpr (congrArg (·*_) balance)
  rw [(mixedAreaMeasure_represents _).2,(mixedAreaMeasure_represents _).2] at id
  exact mul_left_cancel₀ (by positivity : ((k+3:ℕ):ℝ)≠0) id

private theorem include_congr {S T : Submodule ℝ (Space n)} (eq : S=T)
    (ds : Module.finrank ℝ S=r) (dt : Module.finrank ℝ T=r) : includeBody S ds=includeBody T dt := by subst T; rfl

private theorem orthogonal_congr {S T : Submodule ℝ (Space n)} (eq : S=T)
    (ds : Module.finrank ℝ S=r) (dt : Module.finrank ℝ T=r) : orthogonalBody S ds=orthogonalBody T dt := by subst T; rfl

theorem lift_off_block (H : Body (k+3)) (D : Fin k → Body (k+3)) (hc : CriticalCollection (Fin.cons H D))
    (u : Sphere (k+3)) (hu : u.val ∈ (affineSpan ℝ (H : Set (Space (k+3)))).direction) (good : GenericForTail H D u.val)
    (I : SurvivingBlocks H D) (miss : 0 ∉ I.val.val) (g : BalancedBlock (blockTraceEquiv H D hc u hu good I)) :
    ∃ b : BalancedBlock I.val,
      linearImage (tangentCoordinates u) (I.val.embed b.P)=(blockTraceEquiv H D hc u hu good I).embed g.P ∧
      linearImage (tangentCoordinates u) (I.val.embed b.Q)=(blockTraceEquiv H D hc u hu good I).embed g.Q := by
  let J := blockTraceEquiv H D hc u hu good I
  let K := dropHeadIndices I.val.val
  let S := collectionSpan D K
  let L := tangentCoordinates u
  have old : collectionSpan (Fin.cons H D) I.val.val = S := off_block_span I.val miss
  have rank : collectionRank D K = K.card+1 := by
    have eq := I.val.property.2.1
    rw [collectionRank,old] at eq
    have card : I.val.val.card=K.card := by conv_lhs => rw [block_of_missing_head I.val.val miss,Finset.card_map]
    exact eq.trans (congrArg (·+1) card)
  have proj : S.map L=collectionSpan (projectedTail D u) J.val := collectionSpan_linearImage _ _ _
  have dlow : Module.finrank ℝ (S.map L)=K.card+1 := by rw [proj]; exact J.property.2.1
  have oc := orthogonal_congr proj dlow J.property.2.1
  have ic := include_congr proj dlow J.property.2.1
  let F := D ∘ K.orderEmbOfFin rfl
  have inside (j : Fin K.card) : (affineSpan ℝ (F j : Set (Space (k+3)))).direction ≤ S :=
    Finset.le_sup (f:=fun i => (affineSpan ℝ (D i : Set (Space (k+3)))).direction) (K.orderEmbOfFin_mem _ j)
  have mv (P : Body (K.card+1)) := congrArg
    (fun a : Body (k+2) → Body (K.card+1) => mixedVolume (Fin.cons P (a ∘ linearImage L ∘ F))) oc
  have bal := (mv g.P).trans (g.balance.trans (mv g.Q).symm)
  obtain ⟨M,N,mp,nq,balance⟩ := lift_balanced_equal_dimensional_block L S rank dlow F inside g.P g.Q bal
  let ambient : AmbientBalancedBlock I.val := ⟨includeBody S rank M,includeBody S rank N,
    fun _ hx => old.ge (included_inside S rank M hx),fun _ hx => old.ge (included_inside S rank N hx),
    balance_selected_tail H D K rank M N balance⟩
  refine ⟨ambient.toIntrinsic hc,?_,?_⟩
  · change linearImage L (includeBody _ _ (orthogonalBody _ _ ambient.P))=_
    rw [include_project_body_of_subset _ _ _ ambient.insideP]
    exact mp.trans (congrFun ic _)
  · change linearImage L (includeBody _ _ (orthogonalBody _ _ ambient.Q))=_
    rw [include_project_body_of_subset _ _ _ ambient.insideQ]
    exact nq.trans (congrFun ic _)

/-- Any projected summand in the surviving distinguished block lifts to
a pair contained in its original subspace. Its intrinsic balance can
then be restored with the projected-out segment. -/
theorem lift_head_bodies (H : Body (k+3)) (D : Fin k → Body (k+3)) (hc : CriticalCollection (Fin.cons H D))
    (u : Sphere (k+3)) (hu : u.val ∈ (affineSpan ℝ (H : Set (Space (k+3)))).direction) (good : GenericForTail H D u.val)
    (I : SurvivingBlocks H D) (head : 0 ∈ I.val.val) (g : BalancedBlock (blockTraceEquiv H D hc u hu good I)) :
    ∃ M N : Body (I.val.val.card+1),
      linearImage (tangentCoordinates u) (I.val.embed M)=(blockTraceEquiv H D hc u hu good I).embed g.P ∧
      linearImage (tangentCoordinates u) (I.val.embed N)=(blockTraceEquiv H D hc u hu good I).embed g.Q := by
  let J := blockTraceEquiv H D hc u hu good I
  let S := collectionSpan (Fin.cons H D) I.val.val
  let L := tangentCoordinates u
  have eq : S.map L=collectionSpan (projectedTail D u) J.val := projected_head_span hc u hu good I head
  have dim : Module.finrank ℝ (S.map L)=J.val.card+1 := by rw [eq]; exact J.property.2.1
  have inc := include_congr eq dim J.property.2.1
  obtain ⟨M,_,pm⟩ := exists_body_block_lift L S I.val.property.2.1 dim g.P
  obtain ⟨N,_,qn⟩ := exists_body_block_lift L S I.val.property.2.1 dim g.Q
  exact ⟨M,N,pm.trans (congrFun inc _),qn.trans (congrFun inc _)⟩

end AFEquality.SubspaceProduct
