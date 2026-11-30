/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Approximation
import AFEquality.Sufficiency

/-! Passage of the ordinary inequality and the sufficient direction of
Theorem 1 from classical polytopal inputs to arbitrary compact convex
bodies. -/

noncomputable section

namespace AFEquality

open Set MeasureTheory

variable {k : ℕ}

private theorem continuous_pairing {X : Type*} [TopologicalSpace X]
    {U V : X → Body (k+2)} {C : X → Fin k → Body (k+2)} (hU : Continuous U)
    (hV : Continuous V) (hC : Continuous C) : Continuous fun x => afVolume (U x) (V x) (C x) := by
  apply (continuous_mixedVolume _).comp
  apply continuous_pi
  intro i
  refine Fin.cases hU (fun j => ?_) i
  exact Fin.cases hV (fun a => (continuous_apply a).comp hC) j

/-- Hausdorff approximation passes the ordinary AF inequality from polytopes to all bodies. -/
theorem af_of_polytopal_inequality
    (hp : ∀ (P Q : Body (k+2)) (D : Fin k → Body (k+2)), IsPolytope P → IsPolytope Q →
      (∀ i, IsPolytope (D i)) → afVolume P P D * afVolume Q Q D ≤ afVolume P Q D ^ 2)
    (P Q : Body (k+2)) (D : Fin k → Body (k+2)) :
    afVolume P P D * afVolume Q Q D ≤ afVolume P Q D ^ 2 := by
  let S := {x : Body (k+2) × Body (k+2) × (Fin k → Body (k+2)) |
    afVolume x.1 x.1 x.2.2 * afVolume x.2.1 x.2.1 x.2.2 ≤ afVolume x.1 x.2.1 x.2.2 ^ 2}
  have hD : Continuous (fun x : Body (k+2) × Body (k+2) × (Fin k → Body (k+2)) => x.2.2) :=
    continuous_snd.comp continuous_snd
  have hQ : Continuous (fun x : Body (k+2) × Body (k+2) × (Fin k → Body (k+2)) => x.2.1) :=
    continuous_fst.comp continuous_snd
  have hS : IsClosed S := isClosed_le
    ((continuous_pairing continuous_fst continuous_fst hD).mul (continuous_pairing hQ hQ hD))
    ((continuous_pairing continuous_fst hQ hD).pow 2)
  let T := {K : Body (k+2) | IsPolytope K}
  let A := Set.univ.pi (fun _ : Fin k => T)
  have hd : Dense (T ×ˢ (T ×ˢ A)) :=
    (dense_polytopes _).prod ((dense_polytopes _).prod (dense_pi _ fun _ _ => dense_polytopes _))
  have hin : T ×ˢ (T ×ˢ A) ⊆ S := by
    rintro ⟨K,L,C⟩ ⟨hK,hL,hC⟩
    exact hp K L C hK hL fun i => hC i trivial
  exact closure_minimal hin hS (hd (P,Q,D))

/-- The sufficient direction of Theorem 1 reduces to the positive area integral on polytopes
and the ordinary AF inequality on polytopes. Both free bodies and all references in the
conclusion are arbitrary. -/
theorem sufficient_of_polytopal_inputs
    (facet : ∀ C : Fin (k+1) → Body (k+2), (∀ i, IsPolytope (C i)) →
      ∃ μ : FiniteMeasure (Sphere (k+2)), ∀ P : Body (k+2), IsPolytope P →
        ∫ u, sphereSupport P u ∂μ = ((k+2 : ℕ) : ℝ) * mixedVolume (Fin.cons P C))
    (af : ∀ (P Q : Body (k+2)) (D : Fin k → Body (k+2)), IsPolytope P → IsPolytope Q →
      (∀ i, IsPolytope (D i)) → afVolume P P D * afVolume Q Q D ≤ afVolume P Q D ^ 2)
    (C : Fin k → Body (k+2)) :
    ∃ μ : Measure (Sphere (k+2)), IsMixedAreaMeasure (Fin.cons (ballBody _) C) μ ∧
      ∀ K L, EqualityOn C K L μ.support → AFEqualityCase K L C := by
  have h (T : Body (k+2)) := (existsUnique_area_of_polytope_formula facet (Fin.cons T C)).exists
  choose μ area using h
  exact ⟨μ (ballBody _),area _,fun _ _ => equality_of_supported_decomposition μ area
    (fun K L => af_of_polytopal_inequality af K L C)⟩

end AFEquality
