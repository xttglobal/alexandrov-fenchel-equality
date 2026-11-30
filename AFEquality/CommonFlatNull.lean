/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.DenseFlatProbes
import AFEquality.OrderedPairNull

/-! The null separator-value estimate on common hyperplane flats with an
unkinked entry. The third entry is unrestricted. -/

noncomputable section
namespace AFEquality.Separator
open Set Metric MeasureTheory Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "V" => E →L[ℝ] ℝ

private def probeFibers {ι : Type*} (z : E) (v : ι → E) (Ω : Set E) (F : Fin 2 → E → ℝ) :
    Set (Fin 2 → Set V) :=
  {a | ((a 0).Subsingleton ∨ (a 1).Subsingleton) ∧ ∃ C : Set E, Convex ℝ C ∧
    (∀ y ∈ C, ∀ k, y ∈ Ω ∧ subgradOn Ω (F k) y = a k) ∧ ∀ i, ∃ t : ℝ, 0 < t ∧ z+t • v i ∈ C}

private theorem probeFibers_null {ι : Type*} [Fintype ι] (z : E) (b : Basis ι ℝ E)
    (Ω : Set E) (F : Fin 2 → E → ℝ) (ξ : Fin 2 → V → ℝ) (lip : ∀ k, LocallyLipschitz (ξ k)) :
    volume {w : ℝ × ℝ | ∃ a ∈ probeFibers z b Ω F, w.1 ∈ ξ 0 '' a 0 ∧ w.2 ∈ ξ 1 '' a 1} = 0 := by
  let A := probeFibers z b Ω F
  choose C cv constant hits using fun a : A => a.property.2
  choose t pos hit using hits
  apply ordered_pair_union_null b A _ (fun _ ha => ha.1) ξ lip
  intro a ha c hc ne
  exact (ordered_slopes_of_common_transversals Ω F z b C cv t pos hit Subtype.val constant
    (⟨a,ha⟩ : A) ⟨c,hc⟩).resolve_left ne

theorem common_hyperplane_separator_pairs_null (Ω : Set E) (ho : IsOpen Ω) (F : Fin 2 → E → ℝ)
    (hf : ∀ k, ConvexOn ℝ Ω (F k)) (ξ : Fin 2 → V → ℝ) (lip : ∀ k, LocallyLipschitz (ξ k))
    (W : Set E) (sub : W ⊆ Ω)
    (flat : ∀ x ∈ W, ∃ H : Submodule ℝ E, finrank ℝ H + 1 = finrank ℝ E ∧
      ∀ k d, d ∈ H → d ∈ flatDirectionsOn Ω (F k) x)
    (single : ∀ x ∈ W, (subgradOn Ω (F 0) x).Subsingleton ∨ (subgradOn Ω (F 1) x).Subsingleton) :
    volume {w : ℝ × ℝ | ∃ x ∈ W, w.1 ∈ ξ 0 '' subgradOn Ω (F 0) x ∧
      w.2 ∈ ξ 1 '' subgradOn Ω (F 1) x} = 0 := by
  classical
  obtain ⟨D,small,dense⟩ := TopologicalSpace.exists_countable_dense E
  letI : Countable D := small.to_subtype
  let T := {b : Basis (Fin (finrank ℝ E)) ℝ E // ∀ i, b i ∈ D}
  let code (b : T) (i : Fin (finrank ℝ E)) : D := ⟨b.val i,b.property i⟩
  haveI : Countable T := Function.Injective.countable (f := code) (by
    intro a b he
    apply Subtype.ext
    apply DFunLike.ext
    intro i
    exact congrArg Subtype.val (congrFun he i))
  let P (z : D) (b : T) := {w : ℝ × ℝ | ∃ a ∈ probeFibers (z:E) b.val Ω F,
    w.1 ∈ ξ 0 '' a 0 ∧ w.2 ∈ ξ 1 '' a 1}
  have null : volume (⋃ z, ⋃ b, P z b) = 0 := measure_iUnion_null fun z => measure_iUnion_null fun b =>
    probeFibers_null z.val b.val Ω F ξ lip
  apply measure_mono_null _ null
  rintro w ⟨x,hx,h₀,h₁⟩
  obtain ⟨H,rank,inc⟩ := flat x hx
  obtain ⟨r,hr,constant⟩ := common_flat_patch ho (sub hx) F hf H inc
  obtain ⟨z,hz,b,hb,t,pos,hit⟩ := dense_probes_hit_patch dense x H rank hr
  let C := (fun u : H => x+(u:E)) '' ball 0 r
  have cv : Convex ℝ C := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ l q hl hq sum
    refine ⟨l • u+q • v,(convex_ball _ _) hu hv hl hq sum,?_⟩
    change x+(l • (u:E)+q • (v:E)) = l • (x+(u:E))+q • (x+(v:E))
    calc
      _ = (l+q) • x+(l • (u:E)+q • (v:E)) := by rw [sum,one_smul]
      _ = _ := by module
  refine mem_iUnion_of_mem (⟨z,hz⟩ : D) (mem_iUnion_of_mem (⟨b,hb⟩ : T) ?_)
  refine ⟨fun k => subgradOn Ω (F k) x,⟨single x hx,C,cv,?_,?_⟩,h₀,h₁⟩
  · rintro y ⟨v,hv,rfl⟩ k
    exact ⟨(constant v hv).1,(constant v hv).2 k⟩
  · intro i
    obtain ⟨v,hv,eq⟩ := hit i
    exact ⟨t i,pos i,v,hv,eq.symm⟩

/-- Delete coordinate `o` to select the pair. The remaining coordinate of
the simultaneous level triple has no regularity or flatness restriction. -/
theorem common_flat_values_null (dim : finrank ℝ E = 3) {Ω B : Set E} (ho : IsOpen Ω)
    (sub : B ⊆ Ω) (F : Fin 3 → E → ℝ) (hf : ∀ j, ConvexOn ℝ Ω (F j))
    (ξ : Fin 3 → V → ℝ) (lip : ∀ j, LocallyLipschitz (ξ j)) (o : Fin 3) :
    let G (k : Fin 2) := F (o.succAbove k)
    volume {c : Fin 3 → ℝ | ∃ x ∈ B,
      finrank ℝ (Submodule.span ℝ (flatDirectionsOn Ω (∑ k, G k) x)) = 2 ∧
      ((subgradOn Ω (G 0) x).Subsingleton ∨ (subgradOn Ω (G 1) x).Subsingleton) ∧
      ∀ i, c i ∈ ξ i '' subgradOn Ω (F i) x} = 0 := by
  intro G
  let W := {x ∈ B | finrank ℝ (Submodule.span ℝ (flatDirectionsOn Ω (∑ k, G k) x)) = 2 ∧
    ((subgradOn Ω (G 0) x).Subsingleton ∨ (subgradOn Ω (G 1) x).Subsingleton)}
  have inside : W ⊆ Ω := fun _ h => sub h.1
  let P := {w : ℝ × ℝ | ∃ x ∈ W, w.1 ∈ ξ (o.succAbove 0) '' subgradOn Ω (G 0) x ∧
    w.2 ∈ ξ (o.succAbove 1) '' subgradOn Ω (G 1) x}
  have null : volume P = 0 := by
    apply common_hyperplane_separator_pairs_null Ω ho G (fun k => hf (o.succAbove k))
      (fun k => ξ (o.succAbove k)) (fun k => lip (o.succAbove k)) W inside _ (fun _ hx => hx.2.2)
    intro x hx
    let H := Submodule.span ℝ (flatDirectionsOn Ω (∑ k, G k) x)
    refine ⟨H,by change finrank ℝ (Submodule.span ℝ _) + 1 = _; rw [hx.2.1,dim],?_⟩
    have cv : ConvexOn ℝ Ω (∑ k, G k) := by
      rw [Fin.sum_univ_two]
      exact (hf _).add (hf _)
    obtain ⟨p,hp⟩ := subgradOn_nonempty ho cv (inside hx)
    intro k d hd
    have mem : d ∈ flatDirectionsOn Ω (∑ j, G j) x := by
      unfold H at hd
      rw [flatDirectionsOn_eq_lineGerms cv (inside hx) hp,Submodule.span_eq] at hd
      rwa [flatDirectionsOn_eq_lineGerms cv (inside hx) hp]
    exact (flatDirectionsOn_sum ho cv.1 (inside hx) G (fun j => hf (o.succAbove j)) Finset.univ d).mp mem
      k (Finset.mem_univ k)
  let T := MeasurableEquiv.piFinTwo (fun _ => ℝ) ⁻¹' P
  have ht : volume T = 0 := (volume_preserving_piFinTwo (fun _ => ℝ)).quasiMeasurePreserving.preimage_null null
  have prod : volume ((univ : Set ℝ) ×ˢ T) = 0 := by rw [Measure.volume_eq_prod,Measure.prod_prod,ht,mul_zero]
  apply measure_mono_null _ ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) o).quasiMeasurePreserving.preimage_null prod)
  rintro c ⟨x,hx,rank,single,val⟩
  exact ⟨trivial,x,⟨hx,rank,single⟩,val (o.succAbove 0),val (o.succAbove 1)⟩

end AFEquality.Separator
