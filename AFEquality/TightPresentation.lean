/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FacetInterior
import AFEquality.SupportDetermination

noncomputable section
namespace AFEquality.FacetMatrix
open Set
open scoped RealInnerProductSpace

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A bounded positive halfspace presentation has the same intersection after
discarding all halfspaces whose bounding hyperplane misses the body. -/
theorem supportRegion_tight (K : Body n) (u : ι → Space n) (b : ι → ℝ)
    (hb : ∀ i, 0 < b i) (he : (K : Set _) = supportRegion u b) :
    (K : Set (Space n)) = supportRegion (fun i : {i // h K (u i) = b i} => u i) (fun i => b i) := by
  classical
  ext z
  constructor
  · exact fun hz i => (he ▸ hz : z ∈ supportRegion u b) i
  · intro hz
    by_contra hn
    have bad : ∃ i, b i < ⟪u i,z⟫ := by
      by_contra! hall
      exact hn (he.symm ▸ hall)
    obtain ⟨k,hk⟩ := bad
    let r := fun i => ⟪u i,z⟫ / b i
    obtain ⟨i,_,greatest⟩ := Finset.exists_max_image Finset.univ r ⟨k,Finset.mem_univ _⟩
    have hmax : 1 < r i := ((one_lt_div (hb k)).mpr hk).trans_le (greatest k (Finset.mem_univ _))
    have hr : 0 < r i := zero_lt_one.trans hmax
    let y := (r i)⁻¹ • z
    have ye (j : ι) : ⟪u j,y⟫ = ⟪u j,z⟫ / r i := by simp [y,div_eq_inv_mul,real_inner_smul_right]
    have hy : y ∈ supportRegion u b := by
      intro j
      rw [ye,div_le_iff₀ hr]
      have := (div_le_iff₀ (hb j)).mp (greatest j (Finset.mem_univ _))
      linarith only [this, mul_comm (b j) (r i)]
    have equality : ⟪u i,y⟫ = b i := by rw [ye,div_eq_iff hr.ne']; dsimp [r]; field_simp [(hb i).ne']
    have hyK : y ∈ (K : Set _) := by rw [he]; exact hy
    have ht : h K (u i) = b i := le_antisymm
      ((support_le K _).mpr fun x hx => (he ▸ hx : x ∈ supportRegion u b) i)
      (equality ▸ le_support K (innerSL ℝ (u i)) hyK)
    have bound := hz ⟨i,ht⟩
    exact hmax.not_ge ((div_le_one (hb i)).mpr bound)

/-- Restricting to tight facets preserves every active coordinate chart and
deletes coincident normals in a simple presentation. -/
theorem tight_presentation_simple (K : Body n) (u : ι → Space n) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion u b)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Bijective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫)) :
    Function.Injective (fun i : {i // h K (u i) = b i} => u i) ∧
    ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Bijective (fun y : Space n => fun i : activeSet
        (fun j : {i // h K (u i) = b i} => u j) (fun j => b j) x => ⟪u i.val.val,y⟫) := by
  classical
  let T := {i // h K (u i) = b i}
  constructor
  · intro j k eq
    change u j.val = u k.val at eq
    by_contra neq
    have ne : k.val ≠ j.val := fun e => neq (Subtype.ext e.symm)
    obtain ⟨x,hx,rest⟩ := exists_relative_interior_point K u b he (fun x h => (simple x h).2) j.val j.property
    have ht := rest k.val ne
    have hbj : b j.val = b k.val := j.property.symm.trans ((congrArg (h K) eq).trans k.property)
    rw [← eq, hx,hbj] at ht
    exact (lt_irrefl _ ht)
  · intro x hx
    let I := activeSet u b x
    let J := activeSet (fun j : T => u j) (fun j => b j) x
    have tight (i : I) : h K (u i) = b i := by
      have hi : ⟪u i,x⟫ = b i := (Finset.mem_filter.mp i.property).2
      exact le_antisymm ((support_le K _).mpr fun z hz => (he ▸ hz : z ∈ supportRegion u b) i)
        (hi ▸ le_support K (innerSL ℝ (u i)) hx.1)
    let e : I ≃ J :=
      { toFun i := ⟨⟨i,tight i⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp i.property).2⟩⟩
        invFun j := ⟨j.val.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp j.property).2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    constructor
    · intro y z hy
      apply (simple x hx).1
      exact funext fun i => congrFun hy (e i)
    · intro v
      obtain ⟨y,hy⟩ := (simple x hx).2 (fun i => v (e i))
      refine ⟨y,funext fun j => ?_⟩
      have H := congrFun hy (e.symm j)
      change ⟪u j.val.val,y⟫ = v (e (e.symm j)) at H
      simpa only [Equiv.apply_symm_apply] using H

end AFEquality.FacetMatrix
