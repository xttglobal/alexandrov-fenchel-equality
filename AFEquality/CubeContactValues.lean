/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SeparatorClassification

/-! Simultaneously attained values and their complete flat-rank alternative
in the separator-value argument. The only separation input is the geometric
absence of common slopes on the chosen opposite facets. -/

noncomputable section
namespace AFEquality.Separator
open Set Cubical
local notation "X" => Fin 3 → ℝ
local notation "V" => (Fin 3 → ℝ) →L[ℝ] ℝ

theorem fixed_cube_contact_values {Ω : Set X} (ho : IsOpen Ω) (hin : cube (Fin 3) ⊆ Ω)
    (F : Fin 3 → X → ℝ) (hf : ∀ i, ConvexOn ℝ Ω (F i))
    (ξ : Fin 3 → C(V,ℝ))
    (lo : ∀ i x, x ∈ cube (Fin 3) → x i = -1 → ∀ p ∈ subgradOn Ω (F i) x, ξ i p = 0)
    (hi : ∀ i x, x ∈ cube (Fin 3) → x i = 1 → ∀ p ∈ subgradOn Ω (F i) x, ξ i p = 1) :
      ∀ c : Fin 3 → ℝ, (∀ i, c i ∈ Ioo (0:ℝ) 1) →
        let Y := level (fun i => subgradGraph Ω (F i)) (fun i => ξ i) c
        Y.Nonempty ∧ IsCompact Y ∧ Y ⊆ interior (cube (Fin 3)) ∧
        ((convexHull ℝ Y).extremePoints ℝ).Nonempty ∧ (convexHull ℝ Y).extremePoints ℝ ⊆ Y ∧
        ((∀ i, c i ∉ (ξ i) '' openCellSlopes Ω (F i)) → ∀ x ∈ (convexHull ℝ Y).extremePoints ℝ,
          let T (I : Finset (Fin 3)) := flatDirectionsOn Ω (∑ i ∈ I, F i) x
          (∀ I : Finset (Fin 3), I.Nonempty → Module.finrank ℝ (Submodule.span ℝ (T I)) + I.card ≤ 3) ∨
          ∃ I : Finset (Fin 3), I.card = 2 ∧ Module.finrank ℝ (Submodule.span ℝ (T I)) = 2 ∧
            ∀ j ∉ I, ∀ d ∈ T I, d ∈ flatDirectionsOn Ω (F j) x → d = 0) := by
  intro c h
  obtain ⟨ne,comp,inside,extreme,sub⟩ := subgradient_separator_values ho hin F hf (fun i => ξ i)
    (fun i => (ξ i).continuous) lo hi c h
  exact ⟨ne,comp,inside,extreme,sub,fun generic x hx =>
    separator_level_flat_alternative ho hin F hf (fun i => ξ i) c generic hx (inside (sub hx))⟩

theorem cube_contact_values {Ω : Set X} (ho : IsOpen Ω) (hin : cube (Fin 3) ⊆ Ω)
    (F : Fin 3 → X → ℝ) (hf : ∀ i, ConvexOn ℝ Ω (F i))
    (no : ∀ i x, x ∈ cube (Fin 3) → x i = -1 → ∀ y, y ∈ cube (Fin 3) → y i = 1 →
      Disjoint (subgradOn Ω (F i) x) (subgradOn Ω (F i) y)) :
    ∃ ξ : Fin 3 → C(V,ℝ), ∃ A : Fin 3 → Set ℝ, (∀ i, LocallyLipschitz (ξ i)) ∧ (∀ i, (A i).Countable) ∧
      ∀ c : Fin 3 → ℝ, (∀ i, c i ∈ Ioo (0:ℝ) 1) →
        let Y := level (fun i => subgradGraph Ω (F i)) (fun i => ξ i) c
        Y.Nonempty ∧ IsCompact Y ∧ Y ⊆ interior (cube (Fin 3)) ∧
        ((convexHull ℝ Y).extremePoints ℝ).Nonempty ∧ (convexHull ℝ Y).extremePoints ℝ ⊆ Y ∧
        ((∀ i, c i ∉ A i) → ∀ x ∈ (convexHull ℝ Y).extremePoints ℝ,
          let T (I : Finset (Fin 3)) := flatDirectionsOn Ω (∑ i ∈ I, F i) x
          (∀ I : Finset (Fin 3), I.Nonempty → Module.finrank ℝ (Submodule.span ℝ (T I)) + I.card ≤ 3) ∨
          ∃ I : Finset (Fin 3), I.card = 2 ∧ Module.finrank ℝ (Submodule.span ℝ (T I)) = 2 ∧
            ∀ j ∉ I, ∀ d ∈ T I, d ∈ flatDirectionsOn Ω (F j) x → d = 0) := by
  let face (i : Fin 3) (s : ℝ) := cube (Fin 3) ∩ (fun x : X => x i) ⁻¹' {s}
  have hc (i s) : IsCompact (face i s) := isCompact_Icc.inter_right (isClosed_singleton.preimage (continuous_apply i))
  have fac (i) := exists_facet_separator ho (hf i) (hc i (-1)) (hc i 1)
    (inter_subset_left.trans hin) (inter_subset_left.trans hin)
    (fun x hx y hy => no i x hx.1 hx.2 y hy.1 hy.2)
  choose ξ lip low high _ using fac
  let A (i : Fin 3) := ξ i '' openCellSlopes Ω (F i)
  refine ⟨ξ,A,lip,fun i => (countable_openCellSlopes Ω (F i)).image (ξ i),?_⟩
  exact fixed_cube_contact_values ho hin F hf ξ
    (fun i x hx he p hp => low i x ⟨hx,he⟩ p hp)
    (fun i x hx he p hp => high i x ⟨hx,he⟩ p hp)

end AFEquality.Separator
