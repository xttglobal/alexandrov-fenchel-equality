/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SimpleSupportFan
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
namespace AFEquality.FacetMatrix
open Set Filter
open scoped Topology RealInnerProductSpace

/-- A finite closed cover of a preconnected set has connected intersection graph
after discarding the labels whose sets miss it. -/
private theorem closed_cover_chain {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (B : Set X) (hB : IsPreconnected B) (F : ι → Set X) (closed : ∀ i, IsClosed (F i))
    (cover : ∀ x ∈ B, ∃ i, x ∈ F i) (hit : ∀ i, (B ∩ F i).Nonempty) (i j : ι) :
    Relation.ReflTransGen (fun a b => a ≠ b ∧ (B ∩ (F a ∩ F b)).Nonempty) i j := by
  classical
  let R := fun a b => a ≠ b ∧ (B ∩ (F a ∩ F b)).Nonempty
  let S := {k : ι | Relation.ReflTransGen R i k}
  by_contra hj
  let A := ⋃ k ∈ S, F k
  let C := ⋃ k ∈ Sᶜ, F k
  have ha : IsClosed A := S.toFinite.isClosed_biUnion fun k _ => closed k
  have hc : IsClosed C := Sᶜ.toFinite.isClosed_biUnion fun k _ => closed k
  have hb : B ⊆ A ∪ C := by
    intro x hx
    obtain ⟨k,hk⟩ := cover x hx
    by_cases h : k ∈ S
    · exact Or.inl (mem_iUnion₂.mpr ⟨k,h,hk⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨k,h,hk⟩)
  obtain ⟨xi,hxi,hix⟩ := hit i
  obtain ⟨xj,hxj,hjx⟩ := hit j
  obtain ⟨x,hx,hA,hC⟩ := isPreconnected_closed_iff.mp hB A C ha hc hb
    ⟨xi,hxi,mem_iUnion₂.mpr ⟨i,Relation.ReflTransGen.refl,hix⟩⟩
    ⟨xj,hxj,mem_iUnion₂.mpr ⟨j,hj,hjx⟩⟩
  obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp hA
  obtain ⟨l,hl,hxl⟩ := mem_iUnion₂.mp hC
  exact hl ((show Relation.ReflTransGen R i k from hk).tail
    ⟨fun e => hl (e ▸ hk),x,hx,hxk,hxl⟩)

/-- Tight supporting hyperplanes of a bounded positive halfspace presentation
are connected through contacts. In a simple presentation a contact between
two distinct facets occurs on a common ridge. -/
theorem connected_facet_contacts {ι : Type*} [Fintype ι] {n : ℕ}
    (K : Body (n+2)) (u : ι → Space (n+2)) (b : ι → ℝ)
    (hb : ∀ i, 0 < b i) (h0 : (0 : Space (n+2)) ∈ interior (K : Set _))
    (he : (K : Set _) = supportRegion u b) (tight : ∀ i, h K (u i) = b i) (i j : ι) :
    Relation.ReflTransGen (fun a c => a ≠ c ∧ (exposedFace K (u a) ∩ exposedFace K (u c)).Nonempty) i j := by
  classical
  let B := frontier (K : Set (Space (n+2)))
  obtain ⟨e,_,_,eq⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    K.convex ⟨0,h0⟩ K.isCompact.isBounded
  have rank : 1 < Module.rank ℝ (Space (n+2)) := by
    apply lt_of_not_ge
    intro hn
    have h := (FiniteDimensional.finrank_le_iff_rank_le (K := ℝ)
      (V := Space (n+2)) (n := 1)).mpr (by simpa using hn)
    simp only [finrank_euclideanSpace_fin] at h
    omega
  have hB : IsPreconnected B := e.isInducing.isPreconnected_image.mp
    (eq ▸ isPreconnected_sphere rank 0 1)
  let F := fun i => exposedFace K (u i)
  have hc (i) : IsClosed (F i) := ((isExposed_exposedFace K (u i)).isCompact K.isCompact).isClosed
  have cover (x) (hx : x ∈ B) : ∃ i, x ∈ F i := by
    have hxK := K.isCompact.isClosed.closure_subset_iff.mpr Subset.rfl hx.1
    by_contra! hnone
    have strict (i) : ⟪u i,x⟫ < b i :=
      lt_of_le_of_ne ((he ▸ hxK : x ∈ supportRegion u b) i)
        (fun h => hnone i ⟨hxK,h.trans (tight i).symm⟩)
    apply hx.2
    rw [he]
    apply mem_interior_iff_mem_nhds.mpr
    apply eventually_all.2
    intro i
    have hlt : ∀ᶠ y : Space (n+2) in 𝓝 x, ⟪u i,y⟫ < b i :=
      (isOpen_lt (show Continuous (fun y => ⟪u i,y⟫) by fun_prop) continuous_const).mem_nhds (strict i)
    exact hlt.mono fun _ hy => hy.le
  have hit (i) : (B ∩ F i).Nonempty := by
    obtain ⟨x,hx⟩ := exposedFace_nonempty K (u i)
    refine ⟨x,⟨subset_closure hx.1,?_⟩,hx⟩
    intro hi
    have nh := mem_interior_iff_mem_nhds.mp hi
    have ht : Tendsto (fun t : ℝ => t • x) (𝓝[>] 1) (𝓝 x) := by
      have H : Continuous (fun t : ℝ => t • x) := by fun_prop
      simpa using ((H.tendsto 1).mono_left
        (show 𝓝[>] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds))
    have ev : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
    obtain ⟨t,ht1,htx⟩ := (ev.and (ht.eventually nh)).exists
    have hle := (he ▸ htx : t • x ∈ supportRegion u b) i
    rw [real_inner_smul_right,hx.2,tight] at hle
    linarith [mul_lt_mul_of_pos_right ht1 (hb i)]
  induction closed_cover_chain B hB F hc cover hit i j with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨hne,x,_,ha,hc'⟩ := edge
    exact ih.tail ⟨hne,x,ha,hc'⟩

end AFEquality.FacetMatrix
