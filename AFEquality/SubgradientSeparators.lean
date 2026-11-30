/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Subgradients
import AFEquality.SeparatorValues

/-! Attainment and common affine segments for the separator values of convex functions. -/

noncomputable section
namespace AFEquality.Separator

open Set Cubical
variable {m : ℕ}
local notation "X" => Fin m → ℝ
local notation "V" => (Fin m → ℝ) →L[ℝ] ℝ

def subgradGraph (Ω : Set X) (φ : X → ℝ) : Set (X × V) :=
  {z | z.1 ∈ cube (Fin m) ∧ z.2 ∈ subgradOn Ω φ z.1}

/-- In cube coordinates, every simultaneous value in the open unit cube has a compact,
nonempty level set inside the domain cube, and its convex hull has an extreme point. -/
theorem subgradient_separator_values {Ω : Set X} (ho : IsOpen Ω) (hin : cube (Fin m) ⊆ Ω)
    (F : Fin m → X → ℝ) (hf : ∀ i, ConvexOn ℝ Ω (F i))
    (ξ : Fin m → V → ℝ) (hξ : ∀ i, Continuous (ξ i))
    (lo : ∀ i x, x ∈ cube (Fin m) → x i = -1 → ∀ p ∈ subgradOn Ω (F i) x, ξ i p = 0)
    (hi : ∀ i x, x ∈ cube (Fin m) → x i = 1 → ∀ p ∈ subgradOn Ω (F i) x, ξ i p = 1)
    (c : Fin m → ℝ) (hc : ∀ i, c i ∈ Ioo (0:ℝ) 1) :
    let Y := level (fun i => subgradGraph Ω (F i)) ξ c
    Y.Nonempty ∧ IsCompact Y ∧ Y ⊆ interior (cube (Fin m)) ∧
      ((convexHull ℝ Y).extremePoints ℝ).Nonempty ∧ (convexHull ℝ Y).extremePoints ℝ ⊆ Y := by
  let G (i) := subgradGraph Ω (F i)
  have hg (i) : IsCompact (G i) := compact_subgradOn_graph ho isCompact_Icc hin (hf i)
  have hlo (i x) (hx : x ∈ cube (Fin m)) (h : x i = -1) (p) (hp : (x,p) ∈ G i) := lo i x hx h p hp.2
  have hhi (i x) (hx : x ∈ cube (Fin m)) (h : x i = 1) (p) (hp : (x,p) ∈ G i) := hi i x hx h p hp.2
  have hn := level_nonempty G hg (fun i x hx => by
      obtain ⟨p,hp⟩ := subgradOn_nonempty ho (hf i) (hin hx)
      exact ⟨p,hx,hp⟩)
    (fun i x hx => by
      have he : {p | (x,p) ∈ G i} = subgradOn Ω (F i) x := Set.ext (fun _ => and_iff_right hx)
      rw [he]
      exact (convex_subgradOn Ω (F i) x).isPreconnected)
    ξ hξ hlo hhi c hc
  have hk := level_compact G hg ξ hξ c
  refine ⟨hn,hk,?_,extreme_level hn hk⟩
  intro x hx
  let U := ⋂ i : Fin m, {z : X | z i ∈ Ioo (-1:ℝ) 1}
  have hu : IsOpen U := isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  have hsub : U ⊆ cube (Fin m) := fun z hz => mem_cube.mpr fun i =>
    Ioo_subset_Icc_self (mem_iInter.mp hz i)
  exact interior_maximal hsub hu (mem_iInter.mpr (level_strict_coordinates G ξ hlo hhi hc hx))

private theorem transport_subgrad {Ω : Set X} {φ : X → ℝ} {p : V} {x a : X}
    (h : p ∈ subgradOn Ω φ x) (he : φ x+p (a-x) = φ a) : p ∈ subgradOn Ω φ a := by
  intro y hy
  have := h y hy
  simp only [map_sub] at this he ⊢
  linarith

/-- At an extreme point of a separator level hull, the sum of the functions cannot be
affine on any nondegenerate symmetric segment through that point contained in the cube. -/
theorem no_common_affine_segment {Ω : Set X} (hin : cube (Fin m) ⊆ Ω)
    (F : Fin m → X → ℝ) (ξ : Fin m → V → ℝ) (c x d : Fin m → ℝ)
    (he : x ∈ (convexHull ℝ (level (fun i => subgradGraph Ω (F i)) ξ c)).extremePoints ℝ)
    (ha : x+d ∈ cube (Fin m)) (hb : x-d ∈ cube (Fin m))
    (hflat : ∑ i, (F i (x+d) + F i (x-d) - 2 * F i x) = 0) : d = 0 := by
  let Y := level (fun i => subgradGraph Ω (F i)) ξ c
  have hx : x ∈ Y := extremePoints_convexHull_subset he
  choose p hp hpξ using hx.2
  have h₁ (i) : F i x+p i d ≤ F i (x+d) := by simpa using (hp i).2 (x+d) (hin ha)
  have h₂ (i) : F i x-p i d ≤ F i (x-d) := by
    have hh := (hp i).2 (x-d) (hin hb)
    rw [show x-d-x = -d by abel,map_neg] at hh
    simpa only [sub_eq_add_neg] using hh
  have hnon (i) : 0 ≤ F i (x+d) + F i (x-d) - 2 * F i x := by linarith [h₁ i,h₂ i]
  have eq (i) := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnon j)).mp hflat i (Finset.mem_univ i)
  have hA : x+d ∈ Y := by
    refine ⟨ha,fun i => ⟨p i,⟨ha,transport_subgrad (hp i).2 ?_⟩,hpξ i⟩⟩
    simp only [add_sub_cancel_left]
    linarith [eq i,h₁ i,h₂ i]
  have hB : x-d ∈ Y := by
    refine ⟨hb,fun i => ⟨p i,⟨hb,transport_subgrad (hp i).2 ?_⟩,hpξ i⟩⟩
    rw [show x-d-x = -d by abel,map_neg]
    linarith [eq i,h₁ i,h₂ i]
  have seg : x ∈ openSegment ℝ (x+d) (x-d) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    module
  exact add_eq_left.mp (he.2 (subset_convexHull ℝ _ hA) (subset_convexHull ℝ _ hB) seg)

end AFEquality.Separator
