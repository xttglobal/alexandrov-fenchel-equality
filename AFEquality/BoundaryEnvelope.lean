/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! The convex envelope determined by continuous boundary data.
Writing the data as the graph over a compact set also covers non-spherical domains. -/

noncomputable section
namespace AFEquality
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Compactness of the convex hull follows by taking the finite union of the compact
spaces of barycentric combinations of at most dimension-plus-one points. -/
theorem compact_convexHull {S : Set E} (hS : IsCompact S) : IsCompact (convexHull ℝ S) := by
  classical
  let N := Module.finrank ℝ E + 2
  let comb (k : Fin N) (a : (Fin k.val → ℝ) × (Fin k.val → E)) := ∑ j, a.1 j • a.2 j
  let P (k : Fin N) := stdSimplex ℝ (Fin k.val) ×ˢ (univ.pi (fun _ : Fin k.val => S))
  have hP (k : Fin N) : IsCompact (P k) := (isCompact_stdSimplex _ _).prod (isCompact_univ_pi fun _ => hS)
  have e : convexHull ℝ S = ⋃ k, comb k '' P k := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι,hι,z,w,hz,hind,hw,hw₁,hx'⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let k : Fin N := ⟨Fintype.card ι,by
        have h := hind.card_le_finrank_succ
        have h' := (vectorSpan ℝ (range z)).finrank_le
        omega⟩
      let e := (Fintype.equivFin ι).symm
      refine mem_iUnion.mpr ⟨k,⟨(w ∘ e,z ∘ e),⟨⟨fun i => (hw _).le,?_⟩,fun i _ => hz ⟨_,rfl⟩⟩,?_⟩⟩
      · exact (e.sum_comp w).trans hw₁
      · exact (e.sum_comp (fun j => w j • z j)).trans hx'
    · rintro hx
      obtain ⟨k,⟨w,z⟩,⟨hw,hz⟩,rfl⟩ := mem_iUnion.mp hx
      exact mem_convexHull_of_exists_fintype w z hw.1 hw.2 (fun j => hz j trivial) rfl
  rw [e]
  apply isCompact_iUnion
  intro k
  apply (hP k).image
  unfold comb
  fun_prop

def boundaryGraphHull (S : Set E) (φ : E → ℝ) : Set (E × ℝ) :=
  convexHull ℝ ((fun y => (y,φ y)) '' S)

theorem fst_boundaryGraphHull (S : Set E) (φ : E → ℝ) :
    Prod.fst '' boundaryGraphHull S φ = convexHull ℝ S := by
  change (LinearMap.fst ℝ E ℝ) '' convexHull ℝ _ = _
  rw [LinearMap.image_convexHull,image_image]
  simp [Function.comp_def]

theorem compact_boundaryGraphHull {S : Set E} (hS : IsCompact S) {φ : E → ℝ}
    (hφ : ContinuousOn φ S) : IsCompact (boundaryGraphHull S φ) :=
  compact_convexHull (hS.image_of_continuousOn (continuousOn_id.prodMk hφ))

def boundaryEnvelope (S : Set E) (φ : E → ℝ) (x : E) : ℝ :=
  sInf {r | (x,r) ∈ boundaryGraphHull S φ}

theorem envelope_le_iff {S : Set E} (hS : IsCompact S) {φ : E → ℝ} (hφ : ContinuousOn φ S)
    {x : E} (hx : x ∈ convexHull ℝ S) :
    IsLeast {r | (x,r) ∈ boundaryGraphHull S φ} (boundaryEnvelope S φ x) := by
  have hn := hx
  rw [← fst_boundaryGraphHull S φ] at hn
  obtain ⟨⟨y,r⟩,hy,rfl⟩ := hn
  let H := boundaryGraphHull S φ
  let P := H ∩ Prod.fst ⁻¹' {y}
  have hc : IsCompact P := (compact_boundaryGraphHull hS hφ).inter_right (isClosed_singleton.preimage continuous_fst)
  obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn ⟨(y,r),hy,rfl⟩ continuous_snd.continuousOn
  have e : z.1 = y := hz.2
  have min : IsLeast {t | (y,t) ∈ H} z.2 := by
    refine ⟨?_,fun t ht => hm (show (y,t) ∈ P from ⟨ht,rfl⟩)⟩
    change (y,z.2) ∈ H
    rw [← e]
    exact hz.1
  change IsLeast {t | (y,t) ∈ H} (sInf {t | (y,t) ∈ H})
  rw [min.csInf_eq]
  exact min

theorem convex_boundaryEnvelope {S : Set E} (hS : IsCompact S) {φ : E → ℝ} (hφ : ContinuousOn φ S) :
    ConvexOn ℝ (convexHull ℝ S) (boundaryEnvelope S φ) := by
  refine ⟨convex_convexHull _ _,?_⟩
  intro x hx y hy a b ha hb he
  have hmem := (convex_convexHull ℝ ((fun z => (z,φ z)) '' S))
    (envelope_le_iff hS hφ hx).1 (envelope_le_iff hS hφ hy).1 ha hb he
  exact (envelope_le_iff hS hφ ((convex_convexHull ℝ S) hx hy ha hb he)).2 hmem

/-- This envelope is the largest convex function bounded by the original values on the
compact generating set. Any convex extension of the boundary function bounds it below. -/
theorem le_boundaryEnvelope {S : Set E} (hS : IsCompact S) {φ : E → ℝ} (hφ : ContinuousOn φ S)
    {ψ : E → ℝ} (hψ : ConvexOn ℝ (convexHull ℝ S) ψ) (h : ∀ x ∈ S, ψ x ≤ φ x)
    {x : E} (hx : x ∈ convexHull ℝ S) : ψ x ≤ boundaryEnvelope S φ x := by
  have sub : boundaryGraphHull S φ ⊆ {p : E × ℝ | p.1 ∈ convexHull ℝ S ∧ ψ p.1 ≤ p.2} := by
    apply convexHull_min _ hψ.convex_epigraph
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨subset_convexHull ℝ S hz,h z hz⟩
  exact (sub (envelope_le_iff hS hφ hx).1).2

theorem boundaryEnvelope_eq_on_boundary {S : Set E} (hS : IsCompact S) {φ : E → ℝ}
    (hφ : ContinuousOn φ S) (hc : ConvexOn ℝ (convexHull ℝ S) φ) :
    EqOn (boundaryEnvelope S φ) φ S := by
  intro x hx
  have hmem := subset_convexHull ℝ S hx
  exact ((envelope_le_iff hS hφ hmem).2 (subset_convexHull ℝ _ ⟨x,hx,rfl⟩)).antisymm
    (le_boundaryEnvelope hS hφ hc (fun _ _ => le_rfl) hmem)

end AFEquality
