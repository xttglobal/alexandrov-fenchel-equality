/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! Independent representatives of a finite family of sets of vectors. -/
noncomputable section
namespace AFEquality
open Module Submodule Finset

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

private def joined (W : Submodule ℝ E) (V : ι → Submodule ℝ E) (I : Finset ι) :=
  W ⊔ I.sup V

omit [FiniteDimensional ℝ E] in
private theorem joined_mono (W : Submodule ℝ E) (V : ι → Submodule ℝ E)
    {I J : Finset ι} (h : I ⊆ J) : joined W V I ≤ joined W V J :=
  sup_le_sup_left (Finset.sup_mono h) W

private theorem largest_tight (W : Submodule ℝ E) (V : ι → Submodule ℝ E) (S : Finset ι)
    (h : ∀ I ⊆ S, finrank ℝ W + I.card ≤ finrank ℝ (joined W V I)) :
    ∃ T ⊆ S, finrank ℝ W + T.card = finrank ℝ (joined W V T) ∧
      ∀ I ⊆ S, finrank ℝ W + I.card = finrank ℝ (joined W V I) → I ⊆ T := by
  classical
  let tight := S.powerset.filter (fun I => finrank ℝ W + I.card = finrank ℝ (joined W V I))
  have mem (I : Finset ι) : I ∈ tight ↔ I ⊆ S ∧ finrank ℝ W + I.card = finrank ℝ (joined W V I) := by
    simp [tight]
  have hemp : joined W V ∅ = W := by rw [joined,Finset.sup_empty,sup_bot_eq]
  have hrank := congrArg (fun M : Submodule ℝ E => finrank ℝ M) hemp.symm
  obtain ⟨T,hT,hmax⟩ := tight.exists_max_image Finset.card ⟨∅,(mem _).mpr
    ⟨Finset.empty_subset _,by simpa only [Finset.card_empty,add_zero] using hrank⟩⟩
  obtain ⟨hTS,heT⟩ := (mem _).mp hT
  refine ⟨T,hTS,heT,fun I hIS heI => ?_⟩
  have hU : T∪I ⊆ S := Finset.union_subset hTS hIS
  have heU : finrank ℝ W + (T∪I).card = finrank ℝ (joined W V (T∪I)) := by
    have H := finrank_sup_add_finrank_inf_eq (joined W V T) (joined W V I)
    have hu : joined W V T ⊔ joined W V I = joined W V (T∪I) := by
      simp [joined, Finset.sup_union, sup_comm, sup_left_comm]
    rw [hu] at H
    have hcap := finrank_mono (le_inf (joined_mono W V (Finset.inter_subset_left (s₁:=T) (s₂:=I)))
      (joined_mono W V Finset.inter_subset_right))
    have H₁ := h (T∩I) (Finset.inter_subset_left.trans hTS)
    have H₂ := h (T∪I) hU
    have H₃ := Finset.card_union_add_card_inter T I
    omega
  have eq := Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₁:=T) (s₂:=I))
    (hmax _ ((mem _).mpr ⟨hU,heU⟩))
  simpa only [← eq] using (Finset.subset_union_right (s₁:=T) (s₂:=I))

private theorem add_direction_rank (W : Submodule ℝ E) {w : E} (hw : w ∉ W) :
    finrank ℝ (W ⊔ ℝ ∙ w : Submodule ℝ E) = finrank ℝ W + 1 := by
  have hlt : W < W ⊔ ℝ ∙ w := lt_of_le_of_ne le_sup_left (fun he =>
    hw (he ▸ (show w ∈ W ⊔ ℝ ∙ w from (le_sup_right : (ℝ ∙ w) ≤ W ⊔ ℝ ∙ w) (mem_span_singleton_self w))))
  have h1 := finrank_lt_finrank_of_lt hlt
  have h2 := finrank_sup_add_finrank_inf_eq W (ℝ ∙ w)
  have hn : w ≠ 0 := fun he => hw (he ▸ W.zero_mem)
  rw [finrank_span_singleton hn] at h2
  omega

private theorem choose_with_base (A : ι → Set E) (S : Finset ι) (W : Submodule ℝ E)
    (h : ∀ I ⊆ S, finrank ℝ W + I.card ≤ finrank ℝ (joined W (fun i => span ℝ (A i)) I)) :
    ∃ u : ι → E, (∀ i ∈ S, u i ∈ A i) ∧
      finrank ℝ W + S.card ≤ finrank ℝ (joined W (fun i => ℝ ∙ u i) S) := by
  classical
  induction S using Finset.induction_on generalizing W with
  | empty =>
    refine ⟨fun _ => 0,by simp,?_⟩
    rw [joined,Finset.sup_empty,sup_bot_eq]
    simp
  | insert i S hi ih =>
    let V := fun j => span ℝ (A j)
    have hr : ∀ J ⊆ S, finrank ℝ W + J.card ≤ finrank ℝ (joined W V J) :=
      fun J hJ => h J (hJ.trans (Finset.subset_insert _ _))
    obtain ⟨T,hTS,heT,hmax⟩ := largest_tight W V S hr
    have hiT : i ∉ T := fun h => hi (hTS h)
    have hw : ∃ w ∈ A i, w ∉ joined W V T := by
      by_contra! hn
      have hsub : V i ≤ joined W V T := span_le.mpr hn
      have he : joined W V (insert i T) = joined W V T := by
        change W ⊔ (insert i T).sup V = W ⊔ T.sup V
        rw [Finset.sup_insert, sup_left_comm]
        exact sup_eq_right.mpr hsub
      have hc := h (insert i T) (Finset.insert_subset_insert i hTS)
      change finrank ℝ W + (insert i T).card ≤ finrank ℝ (joined W V (insert i T)) at hc
      rw [he,Finset.card_insert_of_notMem hiT] at hc
      omega
    obtain ⟨w,hwA,hw⟩ := hw
    let W' := W ⊔ ℝ ∙ w
    have hwW : w ∉ W := fun h => hw ((le_sup_left : W ≤ joined W V T) h)
    have hdim : finrank ℝ W' = finrank ℝ W+1 := add_direction_rank W hwW
    have hnext (J : Finset ι) (hJ : J ⊆ S) :
        finrank ℝ W' + J.card ≤ finrank ℝ (joined W' V J) := by
      have hs := hr J hJ
      have he : joined W' V J = joined W V J ⊔ ℝ ∙ w := by
        simp [W', joined, sup_assoc, sup_comm, sup_left_comm]
      rw [he,hdim]
      by_cases heq : finrank ℝ W + J.card = finrank ℝ (joined W V J)
      · have hn : w ∉ joined W V J := fun h => hw (joined_mono W V (hmax J hJ heq) h)
        rw [add_direction_rank _ hn]
        omega
      · have H := finrank_mono (le_sup_left : joined W V J ≤ joined W V J ⊔ ℝ ∙ w)
        omega
    obtain ⟨u,hu,hspan⟩ := ih W' hnext
    let v := Function.update u i w
    have hs : S.sup (fun j => ℝ ∙ v j) = S.sup (fun j => ℝ ∙ u j) :=
      Finset.sup_congr rfl (fun j hj => by simp [v, show j ≠ i from fun e => hi (e ▸ hj)])
    refine ⟨v,fun j hj => ?_,?_⟩
    · rcases Finset.mem_insert.mp hj with rfl|hJ
      · simpa [v] using hwA
      · simpa [v,show j ≠ i from fun e => hi (e ▸ hJ)] using hu j hJ
    · change finrank ℝ W + (insert i S).card ≤ finrank ℝ (W ⊔ (insert i S).sup (fun j => ℝ ∙ v j) : Submodule ℝ E)
      rw [Finset.card_insert_of_notMem hi,Finset.sup_insert, hs]
      have hv : v i = w := Function.update_self .. 
      rw [hv, ← sup_assoc]
      change finrank ℝ W + (S.card+1) ≤ finrank ℝ (joined W' (fun j => ℝ ∙ u j) S)
      omega

/-- The vector-space version of the independent representatives theorem. Each
representative is an element of its prescribed set of generators. -/
theorem exists_independent_representatives [Fintype ι] (A : ι → Set E)
    (h : ∀ I : Finset ι, I.card ≤ finrank ℝ (I.sup (fun i => span ℝ (A i)) : Submodule ℝ E)) :
    ∃ u : ι → E, (∀ i, u i ∈ A i) ∧ LinearIndependent ℝ u := by
  classical
  obtain ⟨u,hu,hspan⟩ := choose_with_base A Finset.univ ⊥ (fun I _ => by
    rw [joined,bot_sup_eq,finrank_bot,zero_add]; exact h I)
  refine ⟨u,fun i => hu i (Finset.mem_univ i),linearIndependent_iff_card_le_finrank_span.mpr ?_⟩
  have hle : Finset.univ.sup (fun i => ℝ ∙ u i) ≤ span ℝ (Set.range u) := by
    apply Finset.sup_le
    exact fun i _ => (span_singleton_le_iff_mem _ _).mpr (subset_span ⟨i,rfl⟩)
  rw [joined,bot_sup_eq,finrank_bot,zero_add,Finset.card_univ] at hspan
  exact hspan.trans (finrank_mono hle)

end AFEquality
