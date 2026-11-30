/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FullFlatCell

/-! The extreme-point or two-dimensional common-flat alternative for
simultaneous separator levels on a three-cube. -/

noncomputable section
namespace AFEquality.Separator
open Set Filter Cubical
open scoped Topology
local notation "X" => Fin 3 → ℝ
local notation "V" => (Fin 3 → ℝ) →L[ℝ] ℝ

theorem separator_level_flat_alternative {Ω : Set X} (ho : IsOpen Ω) (hin : cube (Fin 3) ⊆ Ω)
    (F : Fin 3 → X → ℝ) (hf : ∀ i, ConvexOn ℝ Ω (F i))
    (ξ : Fin 3 → V → ℝ) (c : Fin 3 → ℝ)
    (generic : ∀ i, c i ∉ ξ i '' openCellSlopes Ω (F i)) {x : X}
    (he : x ∈ (convexHull ℝ (level (fun i => subgradGraph Ω (F i)) ξ c)).extremePoints ℝ)
    (inter : x ∈ interior (cube (Fin 3))) :
    let T (I : Finset (Fin 3)) := flatDirectionsOn Ω (∑ i ∈ I, F i) x
    (∀ I : Finset (Fin 3), I.Nonempty → Module.finrank ℝ (Submodule.span ℝ (T I)) + I.card ≤ 3) ∨
    ∃ I : Finset (Fin 3), I.card = 2 ∧ Module.finrank ℝ (Submodule.span ℝ (T I)) = 2 ∧
      ∀ j ∉ I, ∀ d ∈ T I, d ∈ flatDirectionsOn Ω (F j) x → d = 0 := by
  classical
  intro T
  let W (I : Finset (Fin 3)) := Submodule.span ℝ (T I)
  have hx : x ∈ Ω := hin (interior_subset inter)
  have hh := (hf 0).1
  have eq (I : Finset (Fin 3)) (d : X) : d ∈ T I ↔ ∀ j ∈ I, d ∈ flatDirectionsOn Ω (F j) x :=
    flatDirectionsOn_sum ho hh hx F hf I d
  have rankE : Module.finrank ℝ X = 3 := by simp
  have sing (j : Fin 3) : Module.finrank ℝ (Submodule.span ℝ (flatDirectionsOn Ω (F j) x)) ≤ 2 := by
    have hmax := (Submodule.span ℝ (flatDirectionsOn Ω (F j) x)).finrank_le
    by_contra! h
    have hfull : Module.finrank ℝ (Submodule.span ℝ (flatDirectionsOn Ω (F j) x)) = Module.finrank ℝ X := by omega
    have mem := extremePoints_convexHull_subset he
    obtain ⟨p,hp,val⟩ := mem.2 j
    exact generic j ⟨p,subgrad_mem_openCellSlopes_of_full_flat (hf j) hx hp.2 hfull,val⟩
  have singleRank (I : Finset (Fin 3)) (hI : I.Nonempty) : Module.finrank ℝ (W I) ≤ 2 := by
    obtain ⟨j,hj⟩ := hI
    exact (Submodule.finrank_mono (Submodule.span_mono (fun d hd => (eq I d).mp hd j hj))).trans (sing j)
  have sumcv (I : Finset (Fin 3)) : ConvexOn ℝ Ω (∑ j ∈ I, F j) := by
    induction I using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact convexOn_const (0:ℝ) hh
    | insert i I hi ih => rw [Finset.sum_insert hi]; exact (hf i).add ih
  have no (d : X) (hd : d ∈ T Finset.univ) : d = 0 := by
    have germ := (mem_flatDirectionsOn_iff_eventually ho (sumcv _) hx d).mp hd
    have ca : Continuous (fun t : ℝ => x+t • d) := by fun_prop
    have cb : Continuous (fun t : ℝ => x-t • d) := by fun_prop
    have ba : ∀ᶠ t : ℝ in 𝓝 0, x+t • d ∈ cube (Fin 3) :=
      (ca.tendsto 0) (by simpa using mem_interior_iff_mem_nhds.mp inter)
    have bb : ∀ᶠ t : ℝ in 𝓝 0, x-t • d ∈ cube (Fin 3) :=
      (cb.tendsto 0) (by simpa using mem_interior_iff_mem_nhds.mp inter)
    obtain ⟨t,⟨⟨_,_,e⟩,ha,hb⟩,ht⟩ := (((germ.and (ba.and bb)).filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
    apply (smul_eq_zero.mp (no_common_affine_segment hin F ξ c x (t • d) he ha hb ?_)).resolve_left ht.ne'
    simp only [Finset.sum_apply] at e
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
    linarith
  have zero : W Finset.univ = ⊥ := by
    apply le_antisymm (Submodule.span_le.mpr (fun d hd => (Submodule.mem_bot ℝ).mpr (no d hd))) bot_le
  by_cases all : ∀ I : Finset (Fin 3), I.Nonempty → Module.finrank ℝ (W I) + I.card ≤ 3
  · exact Or.inl all
  push_neg at all
  obtain ⟨I,hI,bad⟩ := all
  have rank := singleRank I hI
  have cap := I.card_le_univ.trans_eq (Fintype.card_fin 3)
  have proper : I.card ≠ 3 := by
    intro e
    have u := I.eq_univ_of_card (e.trans (Fintype.card_fin 3).symm)
    rw [u,zero] at bad
    simp at bad
  have card : I.card = 2 := by omega
  refine Or.inr ⟨I,card,by change Module.finrank ℝ (W I) = 2; omega,?_⟩
  intro j hj d pair third
  apply no d
  apply (eq _ d).mpr
  intro k _
  by_cases hk : k ∈ I
  · exact (eq I d).mp pair k hk
  · have u : insert j I = Finset.univ := (insert j I).eq_univ_of_card (by simp [hj,card])
    have mem : k ∈ insert j I := u ▸ Finset.mem_univ k
    exact (Finset.mem_insert.mp mem).resolve_right hk ▸ third

end AFEquality.Separator
