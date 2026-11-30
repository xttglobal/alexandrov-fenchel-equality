/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FlatTransversals

/-! Lebesgue-null pairs of separator values for each ordered probe family
when at least one of the two fibers is a singleton. -/

noncomputable section
namespace AFEquality.Separator
open Set MeasureTheory Module
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
local notation "V" => E →L[ℝ] ℝ

theorem ordered_pair_union_null (b : Basis ι ℝ E) (A : Set (Fin 2 → Set V))
    (order : ∀ a ∈ A, ∀ c ∈ A, a ≠ c →
      (∀ k p, p ∈ a k → ∀ q, q ∈ c k → ∀ i, p (b i) ≤ q (b i)) ∨
      (∀ k p, p ∈ a k → ∀ q, q ∈ c k → ∀ i, q (b i) ≤ p (b i)))
    (single : ∀ a ∈ A, (a 0).Subsingleton ∨ (a 1).Subsingleton)
    (ξ : Fin 2 → V → ℝ) (lip : ∀ k, LocallyLipschitz (ξ k)) :
    volume {w : ℝ × ℝ | ∃ a ∈ A, w.1 ∈ ξ 0 '' a 0 ∧ w.2 ∈ ξ 1 '' a 1} = 0 := by
  classical
  let vals (k : Fin 2) (i : ι) (a : A) := (fun p : V => p (b i)) '' a.val k
  let J (k : Fin 2) (i : ι) := {a : A | ∃ s ∈ vals k i a, ∃ t ∈ vals k i a, s < t}
  have count (k : Fin 2) (i : ι) : (J k i).Countable := by
    apply countable_separated_jumps
    intro a c ne
    rcases order _ a.property _ c.property (fun e => ne (Subtype.ext e)) with lo | hi
    · left; rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩; exact lo k p hp q hq i
    · right; rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩; exact hi k p hp q hq i
  let bad := ⋃ k, ⋃ i, J k i
  have small : bad.Countable := countable_iUnion fun k => countable_iUnion (count k)
  have one (a : A) (ha : a ∉ bad) (k : Fin 2) : (a.val k).Subsingleton := by
    intro p hp q hq
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    have notJ : a ∉ J k i := fun h => ha (mem_iUnion_of_mem k (mem_iUnion_of_mem i h))
    let vp := mem_image_of_mem (fun p : V => p (b i)) hp
    let vq := mem_image_of_mem (fun q : V => q (b i)) hq
    exact le_antisymm (le_of_not_gt (fun h => notJ ⟨_,vq,_,vp,h⟩))
      (le_of_not_gt (fun h => notJ ⟨_,vp,_,vq,h⟩))
  let R (a : A) := (ξ 0 '' a.val 0) ×ˢ (ξ 1 '' a.val 1)
  have exceptional : volume (⋃ a ∈ bad, R a) = 0 := by
    apply (measure_biUnion_null_iff small).mpr
    intro a _
    change ((volume : Measure ℝ).prod volume) _ = 0
    dsimp only [R]
    rw [Measure.prod_prod]
    rcases single _ a.property with h | h
    · rw [((h.image _).measure_zero volume),zero_mul]
    · rw [((h.image _).measure_zero volume),mul_zero]
  let encode (p : Fin 2 → V) (j : Fin 2 × ι) := p j.1 (b j.2)
  let C := {g : (Fin 2 × ι) → ℝ | ∃ a : A, a ∉ bad ∧ ∃ p : Fin 2 → V, (∀ k, p k ∈ a.val k) ∧ encode p=g}
  have chain : ∀ g ∈ C, ∀ h ∈ C, g ≤ h ∨ h ≤ g := by
    rintro _ ⟨a,ha,p,hp,rfl⟩ _ ⟨c,hc,q,hq,rfl⟩
    by_cases eq : a=c
    · subst c
      have same : p=q := funext fun k => one a ha k (hp k) (hq k)
      rw [same]
      exact Or.inl le_rfl
    rcases order _ a.property _ c.property (fun e => eq (Subtype.ext e)) with lo | hi
    · exact Or.inl (fun j => lo j.1 _ (hp j.1) _ (hq j.1) j.2)
    · exact Or.inr (fun j => hi j.1 _ (hp j.1) _ (hq j.1) j.2)
  let decode : (ι → ℝ) ≃L[ℝ] (E →L[ℝ] ℝ) := ((b.constr (M' := ℝ) ℝ).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  let part (k : Fin 2) : ((Fin 2 × ι) → ℝ) →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun i => LinearMap.proj (k,i)
  let L (k : Fin 2) := decode.toContinuousLinearMap.comp (part k).toContinuousLinearMap
  have inv (p : Fin 2 → V) (k : Fin 2) : L k (encode p)=p k := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    exact b.constr_basis ℝ _ 
  let f (g : (Fin 2 × ι) → ℝ) := (ξ 0 (L 0 g),ξ 1 (L 1 g))
  have hf : LocallyLipschitz f := ((lip 0).comp (L 0).lipschitz.locallyLipschitz).prodMk
    ((lip 1).comp (L 1).lipschitz.locallyLipschitz)
  apply measure_mono_null _ (measure_union_null (null_ordered_separator_pairs C chain f hf) exceptional)
  rintro w ⟨a,ha,⟨p,hp,px⟩,q,hq,qx⟩
  let c : A := ⟨a,ha⟩
  by_cases hc : c ∈ bad
  · exact Or.inr (mem_iUnion_of_mem c (mem_iUnion_of_mem hc ⟨⟨p,hp,px⟩,q,hq,qx⟩))
  · let P : Fin 2 → V := ![p,q]
    have mem (k : Fin 2) : P k ∈ c.val k := by fin_cases k <;> first | exact hp | exact hq
    exact Or.inl ⟨encode P,⟨c,hc,P,mem,rfl⟩,Prod.ext (by simpa [f,inv,P] using px)
      (by simpa [f,inv,P] using qx)⟩

end AFEquality.Separator
