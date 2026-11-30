/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BlockCompression
import AFEquality.BlockPresentationIntegrals

/-! Simultaneous diagonal compression of all maximal critical blocks in the
original tuple, preserving its mixed area against every exterior body. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped NNReal
variable {k : ℕ}

private theorem reordered_equal_block_area {m q d : ℕ} (h : m=q+d) (S : Submodule ℝ (Space (m+1)))
    (s : Module.finrank ℝ S = d+1) (c : Module.finrank ℝ Sᗮ=q) (F G : Fin m → Body (m+1))
    (R : Fin q → Body (m+1)) (A B : Fin d → Body (d+1)) (v w : Fin d → Space (m+1))
    (fp : (List.ofFn F).Perm (List.ofFn R ++ List.ofFn (fun j => includeBody S s (A j)+pointBody (v j))))
    (gp : (List.ofFn G).Perm (List.ofFn R ++ List.ofFn (fun j => includeBody S s (B j)+pointBody (w j))))
    (eq : mixedAreaMeasure A = mixedAreaMeasure B) : mixedAreaMeasure F = mixedAreaMeasure G := by
  subst m
  apply FiniteMeasure.toMeasure_injective
  rw [area_of_block_presentation S s F R A v fp,area_of_block_presentation S s G R B w gp]
  let E : Fin 2 → Fin d → Body (d+1) := ![A,B]
  let a : Fin 2 → ℝ≥0 := ![1,0]
  let b : Fin 2 → ℝ≥0 := ![0,1]
  have rel : (∑ j, a j • (mixedAreaMeasure (E j)).toMeasure) = ∑ j, b j • (mixedAreaMeasure (E j)).toMeasure := by
    simp [E,a,b,Fin.sum_univ_succ,eq]
  simpa [a,b,E,Fin.sum_univ_succ,blockArea] using ambient_block_measure_relation S s c E a b R rel

/-- Exterior slots can already have been replaced. Only the slots of the
current block are required to agree with their original bodies. -/
theorem compress_one_block (C : Fin k → Body (k+2)) (I : BlockIndex C) (G : Fin k → Body (k+2))
    (untouched : ∀ j ∈ I.val, G j = C j) (M : Body (I.val.card+1))
    (equalArea : mixedAreaMeasure (fun _ : Fin I.val.card => M) = mixedAreaMeasure I.references)
    (X : Body (k+2)) : mixedAreaMeasure (Fin.cons X (I.val.piecewise (fun _ => I.embed M) G)) =
      mixedAreaMeasure (Fin.cons X G) := by
  let S := collectionSpan C I.val
  let H := I.val.piecewise (fun _ => I.embed M) G
  let R : Fin (I.valᶜ.card+1) → Body (k+2) := Fin.cons X (G ∘ I.valᶜ.orderEmbOfFin rfl)
  have inside (j : Fin I.val.card) : (affineSpan ℝ (C (I.val.orderEmbOfFin rfl j) : Set (Space (k+2)))).direction ≤ S :=
    Finset.le_sup (f:=fun i => (affineSpan ℝ (C i : Set (Space (k+2)))).direction) (I.val.orderEmbOfFin_mem _ j)
  choose v hv using fun j => translated_include_projection S I.property.2.1 (C (I.val.orderEmbOfFin rfl j)) (inside j)
  have oldSlots : G ∘ I.val.orderEmbOfFin rfl = fun j => I.embed (I.references j)+pointBody (v j) :=
    funext fun j => (untouched _ (I.val.orderEmbOfFin_mem _ j)).trans (hv j)
  have newSlots : H ∘ I.val.orderEmbOfFin rfl = fun _ : Fin I.val.card => I.embed M + pointBody 0 := by
    funext j
    change (I.val.piecewise (fun _ => I.embed M) G) _ = I.embed M + 0
    rw [Finset.piecewise_eq_of_mem _ _ _ (I.val.orderEmbOfFin_mem _ j),add_zero]
  have rest : H ∘ I.valᶜ.orderEmbOfFin rfl = G ∘ I.valᶜ.orderEmbOfFin rfl := by
    funext j
    simp [Function.comp_apply,H,Finset.piecewise,Finset.mem_compl.mp (I.valᶜ.orderEmbOfFin_mem rfl j)]
  have hp := (partition_list H I.val).cons X
  have gp := (partition_list G I.val).cons X
  rw [rest,newSlots] at hp
  rw [oldSlots] at gp
  have card : I.valᶜ.card+I.val.card=k := by simp
  exact reordered_equal_block_area (q:=I.valᶜ.card+1) (d:=I.val.card) (by omega) S I.property.2.1
    (critical_complement_dimension C I.val I.property.2.1) (Fin.cons X H) (Fin.cons X G) R _ _ _ _
    (by simpa only [R,BlockIndex.embed,S,List.ofFn_cons,List.cons_append] using hp) (by simpa only [R,BlockIndex.embed,S,List.ofFn_cons,List.cons_append] using gp) equalArea

private theorem diagonal_of_spanning {d : ℕ} (hd : 0 < d) (A : Fin d → Body (d+1))
    (span : spanningSpherical (mixedAreaMeasure A).toMeasure) : ∃ M : Body (d+1),
      (0 : Space (d+1)) ∈ interior (M : Set _) ∧ mixedAreaMeasure (fun _ : Fin d => M) = mixedAreaMeasure A := by
  cases d with
  | zero => omega
  | succ m =>
    obtain ⟨M,inside,eq⟩ := minkowski_existence (mixedAreaMeasure A).toMeasure (mixedArea_centered A) span
    exact ⟨M,inside,FiniteMeasure.toMeasure_injective eq⟩

/-- Simultaneously compress every maximal critical set. The compressed tuple has
exactly the same maximal sets and the same mixed-area measure against every
exterior body. Its free slots are unchanged. -/
theorem compress_maximal_blocks (C : Fin k → Body (k+2)) (hc : CriticalCollection C) :
    ∃ (M : (I : BlockIndex C) → Body (I.val.card+1)) (G : Fin k → Body (k+2)),
      (∀ I, (0 : Space (I.val.card+1)) ∈ interior (M I : Set _) ∧
        mixedAreaMeasure (fun _ : Fin I.val.card => M I) = mixedAreaMeasure I.references) ∧
      (∀ I : BlockIndex C, ∀ i ∈ I.val, G i = I.embed (M I)) ∧
      (∀ i, (∀ I : BlockIndex C, i ∉ I.val) → G i = C i) ∧
      CriticalCollection G ∧ (∀ J, MaximalCriticalSet G J ↔ MaximalCriticalSet C J) ∧
      ∀ X, mixedAreaMeasure (Fin.cons X G) = mixedAreaMeasure (Fin.cons X C) := by
  classical
  choose M full area using fun I : BlockIndex C => diagonal_of_spanning (Finset.card_pos.mpr I.property.1) I.references
    (critical_block_nondegeneracy C I.val hc I.property.2.1).2
  have subsets (J : Finset (BlockIndex C)) : ∃ G : Fin k → Body (k+2),
      (∀ I ∈ J, ∀ i ∈ I.val, G i = I.embed (M I)) ∧
      (∀ i, (∀ I ∈ J, i ∉ I.val) → G i = C i) ∧
      ∀ X, mixedAreaMeasure (Fin.cons X G) = mixedAreaMeasure (Fin.cons X C) := by
    induction J using Finset.induction_on with
    | empty => exact ⟨C,by simp,fun _ _ => rfl,fun _ => rfl⟩
    | @insert I J fresh ih =>
      obtain ⟨G,selected,rest,measures⟩ := ih
      let H := I.val.piecewise (fun _ => I.embed (M I)) G
      have apart {L : BlockIndex C} (h : L ∈ J) : Disjoint I.val L.val :=
        maximalCriticalSets_disjoint hc I.property L.property
          (fun e => fresh ((Subtype.ext e : I=L) ▸ h))
      have untouched (j) (hj : j ∈ I.val) : G j = C j := rest j fun L h => Finset.disjoint_left.mp (apart h) hj
      refine ⟨H,?_,?_,fun X => (compress_one_block C I G untouched (M I) (area I) X).trans (measures X)⟩
      · intro L hL i hi
        rcases Finset.mem_insert.mp hL with rfl | old
        · exact Finset.piecewise_eq_of_mem _ _ _ hi
        · exact (Finset.piecewise_eq_of_notMem _ _ _ (fun h => Finset.disjoint_left.mp (apart old) h hi)).trans
            (selected L old i hi)
      · intro i outside
        exact (Finset.piecewise_eq_of_notMem _ _ _ (outside I (Finset.mem_insert_self ..))).trans
          (rest i fun L h => outside L (Finset.mem_insert_of_mem h))
  obtain ⟨G,selected,rest,measure⟩ := subsets Finset.univ
  have select (I : BlockIndex C) (i) (hi : i ∈ I.val) := selected I (Finset.mem_univ I) i hi
  have free (i) (outside : ∀ I : BlockIndex C, i ∉ I.val) := rest i (fun I _ => outside I)
  have dir (I : BlockIndex C) : (affineSpan ℝ (I.embed (M I) : Set (Space (k+2)))).direction = collectionSpan C I.val :=
    full_intrinsic_body_direction _ _ _ ⟨0,full I⟩
  have crit := maximal_critical_preserved C G hc (fun i => by
    by_cases incl : ∃ I : BlockIndex C, i ∈ I.val
    · obtain ⟨I,hi⟩ := incl
      rw [select I i hi,dir]
      exact Finset.le_sup (f:=fun j => (affineSpan ℝ (C j : Set (Space (k+2)))).direction) hi
    · rw [free i (fun I h => incl ⟨I,h⟩)]) (fun J hJ i hi => by
      rw [select ⟨J,hJ⟩ i hi,dir])
  exact ⟨M,G,fun I => ⟨full I,area I⟩,select,free,crit.1,crit.2,measure⟩

end AFEquality.SubspaceProduct
