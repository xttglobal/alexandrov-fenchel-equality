/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolytopeDirections
import AFEquality.AtomicSupport
import AFEquality.FacetWeightsAll
import AFEquality.EssentialCriterion

/-! The support of a polytopal mixed area measure in terms of the mixed volumes of faces. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory
variable {m : ℕ}

/-- The positive face weights give exactly the support, including for translated, flat,
and repeated reference bodies. -/
theorem polytopal_area_support (C : Fin (m+1) → Body (m+2)) (hc : ∀ i, IsPolytope (C i)) :
    ∃ μ : Measure (Sphere (m+2)), IsMixedAreaMeasure C μ ∧
      μ.support = {u | 0 < mixedVolume (fun i => projectedFace (C i) u)} := by
  obtain ⟨S,hn,hs,formula⟩ := polytopal_face_weights_all_tests C hc
  let w (u : Sphere (m+2)) := mixedVolume (fun i => projectedFace (C i) u)
  refine ⟨weightedAtoms S w,⟨inferInstance,fun K => ?_⟩,?_⟩
  · exact (weightedAtoms_integral S w (fun i _ => hn i) (sphereSupport K)).trans (formula K)
  · ext u
    rw [mem_support_weightedAtoms]
    exact ⟨And.right,fun hp => ⟨hs u hp.ne',hp⟩⟩

theorem upper_support_polytopes (C : Fin (m+1) → Body (m+2)) (hc : ∀ i, IsPolytope (C i))
    {μ : Measure (Sphere (m+2))} (hμ : IsMixedAreaMeasure C μ) :
    μ.support ⊆ extremeDirections C := by
  obtain ⟨ν,hν,hs⟩ := polytopal_area_support C hc
  rw [hμ.unique hν,hs]
  intro u hu
  exact (extremeDirections_polytopes_iff C hc u).mpr (essentialCollection_of_mixedVolume_pos _ hu)

theorem schneiderFor_polytopes_of_essential_positive
    (pos : ∀ D : Fin (m+1) → Body (m+1), EssentialCollection D → 0 < mixedVolume D)
    (C : Fin (m+1) → Body (m+2)) (hc : ∀ i, IsPolytope (C i)) : SchneiderFor C := by
  obtain ⟨μ,hμ,hs⟩ := polytopal_area_support C hc
  refine ⟨μ,hμ,Subset.antisymm ((upper_support_polytopes C hc hμ).trans subset_closure) ?_⟩
  apply closure_minimal _ Measure.isClosed_support
  intro u hu
  rw [hs]
  exact pos _ ((extremeDirections_polytopes_iff C hc u).mp hu)

/-- Schneider's support identity for every tuple of arbitrary-dimensional polytopes in
ambient dimension at least two. -/
theorem schneiderFor_polytopes (C : Fin (m+1) → Body (m+2)) (hc : ∀ i, IsPolytope (C i)) :
    SchneiderFor C :=
  schneiderFor_polytopes_of_essential_positive (fun D => (mixedVolume_pos_iff_essentialCollection D).mpr) C hc

end AFEquality
