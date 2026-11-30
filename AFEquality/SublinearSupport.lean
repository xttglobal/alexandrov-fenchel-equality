/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Geometry
import AFEquality.Subgradients
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Representation of finite sublinear functions by support functions of compact convex bodies. -/

noncomputable section
namespace AFEquality
open Set
open scoped RealInnerProductSpace

/-- A finite positively homogeneous subadditive function in Euclidean space is exactly the
support function of a compact convex body. The representing points are its subgradients at zero. -/
theorem body_of_sublinear {n : ℕ} (f : Space n → ℝ)
    (hom : ∀ (a : ℝ), 0 ≤ a → ∀ x, f (a • x) = a * f x)
    (add : ∀ x y, f (x+y) ≤ f x + f y) : ∃ K : Body n, h K = f := by
  have f0 : f 0 = 0 := by simpa using hom 0 le_rfl 0
  have cv : ConvexOn ℝ univ f := by
    refine ⟨convex_univ,fun x _ y _ a b ha hb _ => ?_⟩
    simpa only [hom a ha,hom b hb,smul_eq_mul] using add (a • x) (b • y)
  let S := subgradOn univ f 0
  have compact : IsCompact S := by
    let G := {p : Space n × (Space n →L[ℝ] ℝ) | p.1 ∈ ({0} : Set (Space n)) ∧ p.2 ∈ subgradOn univ f p.1}
    have hg : IsCompact G := compact_subgradOn_graph isOpen_univ isCompact_singleton (subset_univ _) cv
    have e : Prod.snd '' G = S := by
      ext p
      constructor
      · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
        obtain rfl : x = 0 := hx
        exact hy
      · exact fun hp => ⟨(0,p),⟨rfl,hp⟩,rfl⟩
    exact e ▸ hg.image continuous_snd
  let R := (InnerProductSpace.toDual ℝ (Space n)).symm
  let K : Body n := ⟨R '' S,(convex_subgradOn univ f 0).linear_image R.toLinearEquiv.toLinearMap,
    compact.image R.continuous,(subgradOn_nonempty isOpen_univ cv (mem_univ 0)).image _⟩
  have pairing (p : Space n →L[ℝ] ℝ) (x : Space n) : ⟪x,R p⟫ = p x := by
    exact (real_inner_comm _ _).trans (InnerProductSpace.toDual_symm_apply (x:=x) (y:=p))
  refine ⟨K,funext fun x => le_antisymm ?_ ?_⟩
  · apply (support_le K (innerSL ℝ x)).mpr
    rintro _ ⟨p,hp,rfl⟩
    simpa only [f0,zero_add,sub_zero,innerSL_apply_apply,pairing] using hp x (mem_univ _)
  · obtain ⟨p,hp⟩ := subgradOn_nonempty isOpen_univ cv (mem_univ x)
    have h₀ := hp 0 (mem_univ _)
    have h₂ := hp (x+x) (mem_univ _)
    have he : f (x+x) = 2*f x := by rw [← two_smul ℝ x,hom 2 (by norm_num)]
    simp only [zero_sub,map_neg,f0] at h₀
    rw [he,add_sub_cancel_left] at h₂
    have px : p x = f x := by linarith
    have pS : p ∈ S := by
      intro y _
      have hy := hp y (mem_univ _)
      rw [map_sub,px] at hy
      simpa only [f0,zero_add,sub_zero] using (show p y ≤ f y by linarith)
    have hK := le_support K (innerSL ℝ x) (show R p ∈ K from ⟨p,pS,rfl⟩)
    change ⟪x,R p⟫ ≤ h K x at hK
    rwa [pairing,px] at hK

end AFEquality
