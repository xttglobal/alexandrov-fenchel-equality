/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ParabolicBoxMap
import AFEquality.RuledSeparatorChoice

/-! Transport of the supporting slopes and their flat ranks between the
parameter cube and the planar ruling chart. -/

noncomputable section
namespace AFEquality.Parabolic

open Set Module
local notation "X" => Fin 3 → ℝ
local notation "V" => Space 3 →L[ℝ] ℝ
local notation "V₀" => X →L[ℝ] ℝ

/-- A covector in the box coordinates evaluated on ambient tangent vectors. -/
def boxSlope (e : X ≃L[ℝ] Space 3) : V₀ →L[ℝ] V :=
  (ContinuousLinearMap.compL ℝ (Space 3) X ℝ).flip e.symm.toContinuousLinearMap

theorem boxSlope_bijective (e : X ≃L[ℝ] Space 3) : Function.Bijective (boxSlope e) := by
  constructor
  · intro p q h
    ext x
    have eq := congrArg (fun l : V => l (e x)) h
    simpa [boxSlope] using eq
  · intro p
    refine ⟨p.comp e.toContinuousLinearMap,?_⟩
    ext x
    simp [boxSlope]

theorem boxSlope_subgradient (e : X ≃L[ℝ] Space 3) (Ω : Set (Space 3)) (F : Space 3 → ℝ) (x : X) :
    boxSlope e '' subgradOn (e ⁻¹' Ω) (F ∘ e) x = subgradOn Ω F (e x) := by
  ext p
  obtain ⟨q,rfl⟩ := (boxSlope_bijective e).surjective p
  rw [(boxSlope_bijective e).injective.mem_set_image]
  exact subgrad_pullback e Ω F x q

theorem box_flat_span (e : X ≃L[ℝ] Space 3) (Ω : Set (Space 3)) (F : Fin 3 → Space 3 → ℝ)
    (I : Finset (Fin 3)) (x : X) :
    (Submodule.span ℝ (flatDirectionsOn (e ⁻¹' Ω) (∑ j ∈ I, F j ∘ e) x)).map e.toLinearEquiv.toLinearMap =
      Submodule.span ℝ (flatDirectionsOn Ω (∑ j ∈ I, F j) (e x)) := by
  let G := ∑ j ∈ I, F j
  have comp : (∑ j ∈ I, F j ∘ e) = G ∘ e := by
    funext z
    simp [G,Function.comp_def]
  rw [comp]
  let S := flatDirectionsOn (e ⁻¹' Ω) (G ∘ e) x
  have img : e '' S = flatDirectionsOn Ω G (e x) := by
    ext d
    obtain ⟨y,rfl⟩ := e.surjective d
    rw [e.injective.mem_set_image]
    exact flatDirections_pullback e Ω G x y
  rw [Submodule.map_span]
  exact congrArg (Submodule.span ℝ) img

theorem box_flat_rank (e : X ≃L[ℝ] Space 3) (Ω : Set (Space 3)) (F : Fin 3 → Space 3 → ℝ)
    (I : Finset (Fin 3)) (x : X) :
    finrank ℝ (Submodule.span ℝ (flatDirectionsOn (e ⁻¹' Ω) (∑ j ∈ I, F j ∘ e) x)) =
    finrank ℝ (Submodule.span ℝ (flatDirectionsOn Ω (∑ j ∈ I, F j) (e x))) := by
  rw [← box_flat_span e Ω F I x]
  exact (Submodule.equivMapOfInjective _ e.injective _).finrank_eq

end AFEquality.Parabolic
