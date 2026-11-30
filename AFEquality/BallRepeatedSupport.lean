/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.DiagonalSupport

/-! Projection lift of the diagonal support theorem. This covers every
ball and arbitrary single reference in dimension three. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory Extrusion

/-- For a ball slot it suffices to know the support identity for the
projected references in every orientation of a coordinate hyperplane. -/
theorem schneiderFor_cons_ball_of_projections {n : ℕ} (C : Fin n → Body (n+2))
    (proj : ∀ R : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2),
      SchneiderFor (project 0 ∘ Orthogonal.body R ∘ C)) :
    SchneiderFor (Fin.cons (ballBody _) C) := by
  let μ (P : Body (n+2)) := (mixedAreaMeasure (Fin.cons P C)).toMeasure
  let A : Fin (n+1) → Body (n+2) := Fin.cons (ballBody (n+2)) C
  have upper := upper_support_bodies A
  refine ⟨μ (ballBody _),mixedAreaMeasure_represents _,(upper.1.trans upper.2).antisymm ?_⟩
  change closure (extremeDirections (Fin.cons (ballBody _) C)) ⊆ _
  rw [extremeDirections_cons_ball C (le_refl _)]
  apply closure_minimal _ Measure.isClosed_support
  intro u hu
  obtain ⟨R,w,hw,hproj⟩ := exists_extreme_projection C u hu
  let D := Orthogonal.body R ∘ C
  let ν (P : Body (n+2)) := (μ (Orthogonal.body R.symm P)).map (Orthogonal.sphere R)
  have rep (P : Body (n+2)) : IsMixedAreaMeasure (Fin.cons P D) (ν P) := by
    have eq : Orthogonal.body R ∘ Fin.cons (Orthogonal.body R.symm P) C = Fin.cons P D := by
      funext j
      exact Fin.cases (by simp) (fun _ => rfl) j
    exact eq ▸ Orthogonal.area_body R (mixedAreaMeasure_represents _)
  obtain ⟨ρ,hρ,supp⟩ := proj R
  have h : w ∈ ρ.support := supp.symm ▸ subset_closure hproj
  have lift := equatorial_support_lift 0 ν rep hρ (mem_image_of_mem (equator 0) h)
  rw [hw] at lift
  apply (Orthogonal.mem_support_map R _ u).mp
  simpa [ν] using lift

/-- An arbitrary compact convex body repeated in all remaining slots
has the Schneider support identity with a ball in every dimension ≥ 3. -/
theorem schneiderFor_ball_repeated {m : ℕ} (K : Body (m+3)) :
    SchneiderFor (Fin.cons (ballBody _) (fun _ : Fin (m+1) => K)) :=
  schneiderFor_cons_ball_of_projections _ (fun R => schneiderFor_repeated (project 0 (Orthogonal.body R K)))

/-- The canonical support in the dimension-three Alexandrov–Fenchel
equality criterion is the closure of the extreme directions for every
reference body, including lower-dimensional ones. -/
theorem ball_support_three (C : Fin 1 → Body 3) : SchneiderFor (Fin.cons (ballBody _) C) := by
  have eq : C = fun _ => C 0 := funext fun i => congrArg C (Subsingleton.elim i 0)
  rw [eq]
  exact schneiderFor_ball_repeated (m := 0) (C 0)

end AFEquality
