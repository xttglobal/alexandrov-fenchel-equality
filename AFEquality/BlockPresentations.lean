/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MaximalBlockSupport
import AFEquality.BlockDomination
import AFEquality.BladeBlockTests

/-! Reindexing and translating block presentations without changing their
mixed area measures. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped NNReal RealInnerProductSpace
variable {m q d k : ℕ}

theorem mixedArea_list_perm (F G : Fin m → Body (m+1)) (perm : (List.ofFn F).Perm (List.ofFn G)) :
    (mixedAreaMeasure F).toMeasure = (mixedAreaMeasure G).toMeasure := by
  apply measure_ext_support
  intro K
  rw [(mixedAreaMeasure_represents _).2,(mixedAreaMeasure_represents _).2]
  congr 1
  unfold mixedVolume
  simp only [List.ofFn_cons]
  rw [volumeDifferences_perm (perm.cons K)]

theorem mixedArea_translate_each (F : Fin m → Body (m+1)) (v : Fin m → Space (m+1)) :
    (mixedAreaMeasure (fun j => F j+pointBody (v j))).toMeasure = (mixedAreaMeasure F).toMeasure := by
  apply measure_ext_support
  intro K
  rw [(mixedAreaMeasure_represents _).2,(mixedAreaMeasure_represents _).2,mixedVolume_translate_references]

theorem area_of_block_presentation (S : Submodule ℝ (Space (q+d+1))) (s : Module.finrank ℝ S = d+1)
    (F : Fin (q+d) → Body (q+d+1)) (R : Fin q → Body (q+d+1)) (A : Fin d → Body (d+1))
    (v : Fin d → Space (q+d+1)) (perm : (List.ofFn F).Perm
      (List.ofFn R ++ List.ofFn (fun j => includeBody S s (A j)+pointBody (v j)))) :
    (mixedAreaMeasure F).toMeasure = (blockArea S s R A).toMeasure := by
  let inc := includeBody S s
  let G := Fin.append R (inc ∘ A)
  let w : Fin (q+d) → Space (q+d+1) := Fin.append (fun _ => 0) v
  have family : (fun j => G j+pointBody (w j)) = Fin.append R (fun j => inc (A j)+pointBody (v j)) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [G,w,Fin.append_left]
      change R i+0=R i
      simp
    · simp [G,w]
  have order : (List.ofFn F).Perm (List.ofFn fun j => G j+pointBody (w j)) := by
    rwa [family,List.ofFn_fin_append]
  exact (mixedArea_list_perm _ _ order).trans (mixedArea_translate_each G w)

/-- Domination with arbitrary ambient indexing and independently translated
block slots. -/
theorem reordered_block_domination (hm : m=q+d) (S : Submodule ℝ (Space (m+1))) (s : Module.finrank ℝ S = d+1)
    (c : Module.finrank ℝ Sᗮ = q) (F G : Fin m → Body (m+1)) (R : Fin q → Body (m+1))
    (A B : Fin d → Body (d+1)) (v w : Fin d → Space (m+1))
    (fperm : (List.ofFn F).Perm (List.ofFn R ++ List.ofFn (fun j => includeBody S s (A j)+pointBody (v j))))
    (gperm : (List.ofFn G).Perm (List.ofFn R ++ List.ofFn (fun j => includeBody S s (B j)+pointBody (w j))))
    (sp : spanningSpherical (mixedAreaMeasure A).toMeasure)
    (a : ℝ≥0) (bound : (mixedAreaMeasure B).toMeasure ≤ a • (mixedAreaMeasure A).toMeasure) :
    (mixedAreaMeasure G).toMeasure.support ⊆ (mixedAreaMeasure F).toMeasure.support := by
  subst m
  rw [area_of_block_presentation S s F R A v fperm,area_of_block_presentation S s G R B w gperm]
  exact (ambient_block_domination S s c A B a R sp bound).2

def replaceCriticalBlock (C : Fin k → Body (k+2)) (I : Finset (Fin k)) (d : collectionRank C I = I.card+1)
    (P : Body (I.card+1)) (j : Fin k) : Body (k+2) :=
  if j ∈ I then includeBody (collectionSpan C I) d P else C j

theorem replace_area_support_subset (C : Fin k → Body (k+2)) (hc : CriticalCollection C)
    (I : Finset (Fin k)) (d : collectionRank C I = I.card+1) (P : Body (I.card+1)) (X : Body (k+2))
    (a : ℝ≥0) (bound : (mixedAreaMeasure (fun _ : Fin I.card => P)).toMeasure ≤
      a • (mixedAreaMeasure (orthogonalBody (collectionSpan C I) d ∘ C ∘ I.orderEmbOfFin rfl)).toMeasure) :
    (mixedAreaMeasure (Fin.cons X (replaceCriticalBlock C I d P))).toMeasure.support ⊆
      (mixedAreaMeasure (Fin.cons X C)).toMeasure.support := by
  let S := collectionSpan C I
  let A := orthogonalBody S d ∘ C ∘ I.orderEmbOfFin rfl
  let G := replaceCriticalBlock C I d P
  let R : Fin (Iᶜ.card+1) → Body (k+2) := Fin.cons X (C ∘ Iᶜ.orderEmbOfFin rfl)
  have card : Iᶜ.card+I.card = k := by simp
  have inside (j : Fin I.card) : (affineSpan ℝ (C (I.orderEmbOfFin rfl j) : Set (Space (k+2)))).direction ≤ S :=
    Finset.le_sup (f:=fun i => (affineSpan ℝ (C i : Set (Space (k+2)))).direction) (I.orderEmbOfFin_mem _ j)
  choose v hv using fun j => translated_include_projection S d (C (I.orderEmbOfFin rfl j)) (inside j)
  have CP : C ∘ I.orderEmbOfFin rfl = fun j => includeBody S d (A j)+pointBody (v j) := funext hv
  have GC : G ∘ Iᶜ.orderEmbOfFin rfl = C ∘ Iᶜ.orderEmbOfFin rfl := by
    funext j
    exact if_neg (Finset.mem_compl.mp (Iᶜ.orderEmbOfFin_mem _ j))
  have GI : G ∘ I.orderEmbOfFin rfl = fun _ : Fin I.card => includeBody S d P + pointBody 0 := by
    funext j
    change replaceCriticalBlock C I d P (I.orderEmbOfFin rfl j)=_+0
    rw [replaceCriticalBlock,if_pos (I.orderEmbOfFin_mem rfl j),add_zero]
  have fperm := (partition_list C I).cons X
  have gperm := (partition_list G I).cons X
  rw [CP] at fperm
  rw [GC,GI] at gperm
  have pos := critical_block_nondegeneracy C I hc d
  apply reordered_block_domination (q:=Iᶜ.card+1) (d:=I.card) (by omega) S d (critical_complement_dimension C I d)
    (Fin.cons X C) (Fin.cons X G) R A (fun _ => P) v (fun _ => 0) _ _ pos.2 a bound
  · simpa only [R,List.ofFn_cons,List.cons_append] using fperm
  · simpa only [R,List.ofFn_cons,List.cons_append] using gperm

end AFEquality.SubspaceProduct
