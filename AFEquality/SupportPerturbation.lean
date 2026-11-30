/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SimpleSupportFan
import AFEquality.Auxiliary

/-! The open chamber of support heights of a simple polytope. -/

noncomputable section

namespace AFEquality.FacetMatrix

open Set Filter
open scoped Topology RealInnerProductSpace Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

private theorem vertex_continuation (u : ι → Space n) (h : ι → ℝ) (x : Space n)
    (hx : x ∈ supportRegion u h)
    (simple : Function.Bijective (fun y : Space n => fun i : activeSet u h x => ⟪u i,y⟫)) :
    ∃ V : (ι → ℝ) → Space n, Continuous V ∧ V h = x ∧
      (∀ b i, ⟪u i,x⟫ = h i → ⟪u i,V b⟫ = b i) ∧
      ∀ᶠ b in 𝓝 h, V b ∈ supportRegion u b := by
  classical
  let I := activeSet u h x
  let E : Space n →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun i => (innerSL ℝ (u i)).toLinearMap
  let e := LinearEquiv.ofBijective E simple
  let V := fun b : ι → ℝ => e.symm (fun j : I => b j)
  have hV : Continuous V := e.symm.toLinearMap.continuous_of_finiteDimensional.comp (continuous_pi fun i : I => continuous_apply (i:ι))
  have base : V h = x := by
    apply e.injective
    rw [show e (V h) = _ from e.apply_symm_apply _]
    exact funext fun i => (Finset.mem_filter.mp i.property).2.symm
  have contact (b : ι → ℝ) (i : ι) (hi : ⟪u i,x⟫ = h i) : ⟪u i,V b⟫ = b i :=
    congrFun (e.apply_symm_apply (fun j : I => b j)) ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  refine ⟨V,hV,base,contact,eventually_all.2 fun i => ?_⟩
  by_cases hi : ⟪u i,x⟫ = h i
  · exact Eventually.of_forall fun b => (contact b i hi).le
  · have hi' : ⟪u i,V h⟫ < h i := base ▸ lt_of_le_of_ne (hx i) hi
    have cont : Continuous (fun b => ⟪u i,V b⟫) := continuous_const.inner hV
    exact Eventually.mono ((isOpen_lt cont (continuous_apply i)).mem_nhds hi') fun _ hb => le_of_lt hb

private theorem exists_touching_vertex (K : Body n) (w : Space n) :
    ∃ x ∈ (K : Set (Space n)).extremePoints ℝ, ⟪w,x⟫ = AFEquality.h K w := by
  have hF := isExposed_exposedFace K w
  obtain ⟨x,hx⟩ := (hF.isCompact K.isCompact).extremePoints_nonempty (exposedFace_nonempty K w)
  exact ⟨x,hF.isExtreme.extremePoints_subset_extremePoints hx,hx.1.2⟩

/-- Nearby support heights are realized exactly at each tight facet, and the
new and old bodies have identical equivalence relations on exposing normals. -/
theorem eventually_realize_support_heights (K : Body n) (u : ι → Space n) (h : ι → ℝ)
    (hh : ∀ i, 0 < h i) (hK : (K : Set (Space n)) = supportRegion u h) (hpoly : IsPolytope K)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Bijective (fun y : Space n => fun i : activeSet u h x => ⟪u i,y⟫)) :
    ∀ᶠ b in 𝓝 h, ∃ R : Body n, (R : Set (Space n)) = supportRegion u b ∧ IsPolytope R ∧
      (0 : Space n) ∈ interior (R : Set _) ∧ faceRefines K R ∧ faceRefines R K ∧
      ∀ i, AFEquality.h K (u i) = h i → AFEquality.h R (u i) = b i := by
  classical
  let E := (K : Set (Space n)).extremePoints ℝ
  have hE : E.Finite := by
    dsimp only [E]
    rw [hK]
    exact finite_extremePoints_supportRegion u h
  letI : Fintype E := hE.fintype
  have continuation (x : E) := vertex_continuation u h x.val (hK ▸ x.property.1) (simple _ x.property)
  choose V cont base contact nearby using continuation
  have allnear : ∀ᶠ b in 𝓝 h, ∀ x : E, V x b ∈ supportRegion u b := eventually_all.2 nearby
  have hn := eventually_normal_cones_refine u h hh (hK ▸ K.isCompact)
  have height : ∀ᶠ b : ι → ℝ in 𝓝 h, ∀ i, 0 < b i ∧ b i < 2*h i := by
    apply eventually_all.2
    intro i
    have h1 : ∀ᶠ b : ι → ℝ in 𝓝 h, 0 < b i := (isOpen_lt continuous_const (continuous_apply i)).mem_nhds (hh i)
    have h2 : ∀ᶠ b : ι → ℝ in 𝓝 h, b i < 2*h i := (isOpen_lt (continuous_apply i) continuous_const).mem_nhds (by dsimp; linarith [hh i])
    exact h1.and h2
  filter_upwards [allnear,hn,height] with b hb hcone hheight
  have h0 : (0 : Space n) ∈ interior (supportRegion u b) := by
    apply mem_interior_iff_mem_nhds.mpr
    apply eventually_all.2
    intro i
    have H : ∀ᶠ x : Space n in 𝓝 0, ⟪u i,x⟫ < b i :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp [hheight i])
    exact H.mono fun _ hx => hx.le
  have hc : IsCompact (supportRegion u b) := by
    have hk : IsCompact (supportRegion u h) := hK ▸ K.isCompact
    apply (hk.image (show Continuous (fun x : Space n => (2:ℝ) • x) by fun_prop)).of_isClosed_subset (supportRegion_isClosed u b)
    intro x hx
    refine ⟨(2:ℝ)⁻¹ • x,?_,by simp [smul_smul]⟩
    intro i
    rw [real_inner_smul_right]
    linarith [hx i,(hheight i).2]
  let R : Body n := ⟨_,convex_supportRegion u b,hc,⟨0,interior_subset h0⟩⟩
  have hR : IsPolytope R := isPolytope_of_supportRegion R u b rfl
  refine ⟨R,rfl,hR,h0,face_equality_of_vertex_cones K R hpoly ?_,face_equality_of_vertex_cones R K hR ?_,?_⟩
  · intro x hx
    let e : E := ⟨x,hx⟩
    refine ⟨V e b,hb e,?_⟩
    change ∀ v, (∀ z ∈ (K : Set _), ⟪v,z⟫ ≤ ⟪v,x⟫) → ∀ z ∈ supportRegion u b, ⟪v,z⟫ ≤ ⟪v,V e b⟫
    rw [hK]
    exact transfer_supporting_normal u (hK ▸ hx.1) (contact e b)
  · intro x hx
    change ∃ y ∈ (K : Set _), ∀ v : Space n, (∀ z ∈ supportRegion u b, ⟪v,z⟫ ≤ ⟪v,x⟫) → ∀ z ∈ (K : Set _), ⟪v,z⟫ ≤ ⟪v,y⟫
    rw [hK]
    exact hcone x hx.1
  · intro i hi
    obtain ⟨x,hx,he⟩ := exists_touching_vertex K (u i)
    let e : E := ⟨x,hx⟩
    have H := le_support R (innerSL ℝ (u i)) (hb e)
    change ⟪u i,V e b⟫ ≤ _ at H
    rw [contact e b i (he.trans hi)] at H
    exact le_antisymm ((support_le R _).2 fun z hz => (show z ∈ supportRegion u b from hz) i) H

/-- Every signed vector of facet heights is the difference between a
same-fan support vector and a positive multiple of the base support vector. -/
theorem signed_support_realization (K : Body n) (u : ι → Space n) (h : ι → ℝ)
    (hh : ∀ i, 0 < h i) (hK : (K : Set (Space n)) = supportRegion u h) (hpoly : IsPolytope K)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Bijective (fun y : Space n => fun i : activeSet u h x => ⟪u i,y⟫)) (v : ι → ℝ) :
    ∃ (R : Body n) (a : ℝ), 0 < a ∧ IsPolytope R ∧ faceRefines K R ∧ faceRefines R K ∧
      ∀ i, AFEquality.h K (u i) = h i → AFEquality.h R (u i) = v i + a*h i := by
  have H := eventually_realize_support_heights K u h hh hK hpoly simple
  have hc : Continuous (fun t : ℝ => fun i => h i + t*v i) := by fun_prop
  have lim : Tendsto (fun t : ℝ => fun i => h i+t*v i) (𝓝[>] 0) (𝓝 h) := by
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,R,_,hR,_,hKR,hRK,he⟩ := (hpos.and (lim.eventually H)).exists
  have hti := inv_pos.mpr ht
  refine ⟨t⁻¹ • R,t⁻¹,hti,hR.smul _,hKR.smul hti.le,?_,?_⟩
  · intro p q hEq
    apply hRK p q
    rw [exposedFace_smul_body _ _ hti, exposedFace_smul_body _ _ hti] at hEq
    have h' := congrArg (fun S : Set (Space n) => t • S) hEq
    simpa only [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] using h'
  · intro i hi
    rw [h_smul hti.le, he i hi]
    field_simp
    ring

end AFEquality.FacetMatrix
