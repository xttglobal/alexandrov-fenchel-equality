/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FacetInduction
import AFEquality.FacetChart

noncomputable section
open Set MeasureTheory
open scoped Pointwise

namespace AFEquality

theorem projectedFace_pointBody {n : ℕ} (x : Space (n+1)) (u : Sphere (n+1)) :
    projectedFace (pointBody x) u = pointBody (tangentCoordinates u x) := by
  have face : exposedFace (pointBody x) u.val = {x} := by
    ext y
    change (y ∈ ({x} : Set _) ∧ _) ↔ y ∈ ({x} : Set _)
    simp only [mem_singleton_iff, h_point]
    exact ⟨And.left, fun h => ⟨h, h ▸ rfl⟩⟩
  apply SetLike.coe_injective
  change tangentCoordinates u '' exposedFace (pointBody x) u.val = {tangentCoordinates u x}
  rw [face, Set.image_singleton]

private theorem mixedVolume_translated_tuple {m : ℕ} (D : Fin (m+1) → Body (m+1))
    (v : Fin (m+1) → Space (m+1)) :
    mixedVolume (fun i => D i + pointBody (v i)) = mixedVolume D := by
  let F := fun i => D i + pointBody (v i)
  change mixedVolume F = _
  rw [← Fin.cons_self_tail F]
  change mixedVolume (Fin.cons (D 0 + pointBody (v 0))
    (fun j => Fin.tail D j + pointBody (Fin.tail v j))) = _
  rw [mixedVolume_translate_first, mixedVolume_translate_references, Fin.cons_self_tail]

/-- Translating each reference body independently preserves its mixed face weight in every
direction. The coordinates of the induced translations are the tangential projections. -/
theorem mixed_face_weight_translate {m : ℕ} (C : Fin (m+1) → Body (m+2))
    (v : Fin (m+1) → Space (m+2)) (u : Sphere (m+2)) :
    mixedVolume (fun i => projectedFace (C i + pointBody (v i)) u) =
      mixedVolume (fun i => projectedFace (C i) u) := by
  simp_rw [projectedFace_add, projectedFace_pointBody]
  exact mixedVolume_translated_tuple _ _

/-- Discrete mixed-area formula for arbitrary polytopal references, including flat
ones, and every compact convex test. Every direction of positive mixed face
weight belongs to this fixed finite set. -/
theorem polytopal_face_weights_all_tests {m : ℕ} (C : Fin (m+1) → Body (m+2))
    (hc : ∀ i, IsPolytope (C i)) :
    ∃ S : Finset (Sphere (m+2)),
      (∀ u, 0 ≤ mixedVolume (fun i => projectedFace (C i) u)) ∧
      (∀ u, mixedVolume (fun i => projectedFace (C i) u) ≠ 0 → u ∈ S) ∧
      ∀ P : Body (m+2),
        ∑ u ∈ S, h P u.val * mixedVolume (fun i => projectedFace (C i) u) =
          ((m+2 : ℕ) : ℝ) * mixedVolume (Fin.cons P C) := by
  classical
  choose x hx using fun i => (C i).nonempty
  let D := fun i => C i + pointBody (-x i)
  have hD (i) : IsPolytope (D i) := (hc i).add (isPolytope_pointBody _)
  have cen (i) : (0 : Space (m+2)) ∈ D i := by
    exact ⟨x i, hx i, -x i, rfl, add_neg_cancel _⟩
  obtain ⟨S,hn,hs,formula⟩ := centered_polytopal_facet_formula
    (fun E => (existsUnique_mixedAreaMeasure m E).exists) D hD cen
  let W := fun u : Sphere (m+2) => mixedVolume (fun i => projectedFace (C i) u)
  have w (u : Sphere (m+2)) : mixedVolume (fun i => projectedFace (D i) u) = W u :=
    mixed_face_weight_translate C (fun i => -x i) u
  simp_rw [w] at hs hn formula
  obtain ⟨μ,hμ⟩ := finiteMeasure_of_face_weights S W (fun u _ => hn u)
  have area : IsMixedAreaMeasure C μ := by
    apply isMixedAreaMeasure_of_centered_tests
    intro P hp p₀
    rw [hμ P, formula P hp p₀]
    exact congrArg (fun a : ℝ => ((m+2 : ℕ) : ℝ) * a)
      (mixedVolume_translate_references P C (fun i => -x i))
  exact ⟨S,hn,hs,fun P => (hμ P).symm.trans (area.2 P)⟩

end AFEquality
