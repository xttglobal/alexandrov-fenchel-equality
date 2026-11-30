/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ThreeDimensionalSupport

/-! At a ray touching cone every free-slot support lifts to the selected
body. For triples in four dimensions this excludes such normals from any
failure of the lower bound. -/

noncomputable section
namespace AFEquality
open Set Metric MeasureTheory Module Extrusion

theorem touching_rank_orthogonal {n : ℕ} (R : Space n ≃ₗᵢ[ℝ] Space n) (K : Body n) (u : Space n) :
    finrank ℝ (Submodule.span ℝ (touchingCone (Orthogonal.body R K) (R u))) =
      finrank ℝ (Submodule.span ℝ (touchingCone K u)) := by
  let T := Submodule.span ℝ (touchingCone K u)
  have img : R '' touchingCone K u = touchingCone (Orthogonal.body R K) (R u) := by
    ext v
    obtain ⟨z,rfl⟩ := R.surjective v
    rw [R.injective.mem_set_image,Orthogonal.touchingCone_body]
  have same := (Submodule.equivMapOfInjective R.toLinearEquiv.toLinearMap R.injective T).finrank_eq
  rw [show T.map R.toLinearEquiv.toLinearMap = Submodule.span ℝ (touchingCone (Orthogonal.body R K) (R u)) by
    rw [← img]; exact Submodule.map_span R.toLinearEquiv.toLinearMap (touchingCone K u)] at same
  exact same.symm

/-- Support propagation at a ray touching cone, directly on the unit sphere. -/
theorem ray_lifts_support {m : ℕ} (K L : Body (m+2)) (C : Fin m → Body (m+2)) (u : Sphere (m+2))
    (ray : finrank ℝ (Submodule.span ℝ (touchingCone K u.val)) = 1)
    (mem : u ∈ (mixedAreaMeasure (Fin.cons L C) : Measure _).support) :
    u ∈ (mixedAreaMeasure (Fin.cons K C) : Measure _).support := by
  let i : Fin (m+2) := 0
  let w := gnomonic i 0
  let R := Submodule.reflection (ℝ ∙ (u.val-w.val))ᗮ
  have eq : Orthogonal.sphere R u = w := by
    apply Subtype.ext
    apply Submodule.reflection_sub
    rw [mem_sphere_zero_iff_norm.mp u.property,mem_sphere_zero_iff_norm.mp w.property]
  let D := Orthogonal.body R ∘ C
  have move (P : Body (m+2)) : w ∈ (mixedAreaMeasure (Fin.cons (Orthogonal.body R P) D) : Measure _).support ↔
      u ∈ (mixedAreaMeasure (Fin.cons P C) : Measure _).support := by
    have tuple : Orthogonal.body R ∘ Fin.cons P C = Fin.cons (Orthogonal.body R P) D :=
      funext fun j => Fin.cases rfl (fun _ => rfl) j
    have repr := Orthogonal.area_body R (mixedAreaMeasure_represents (Fin.cons P C))
    rw [tuple] at repr
    rw [(mixedAreaMeasure_represents _).unique repr,← eq]
    exact Orthogonal.mem_support_map R _ u
  have pole : R u.val = chartVector i 0 := by
    have same := congrArg Subtype.val eq
    change R u.val = ‖chartVector i 0‖⁻¹ • chartVector i 0 at same
    simpa [chartVector] using same
  have rank := touching_rank_orthogonal R K u.val
  rw [pole,ray] at rank
  have fRank := chart_flat_finrank i (Orthogonal.body R K) 0
  rw [rank] at fRank
  apply (move K).mp (no_chart_flat_lifts_support i _ (Orthogonal.body R L) D ?_ ((move L).mpr mem))
  intro d hd
  have bot : Submodule.span ℝ (symmetricFlatDirections (chartFunction i (Orthogonal.body R K)) 0) = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  exact (Submodule.mem_bot ℝ).mp (bot ▸ Submodule.subset_span hd)

/-- The lower inclusion for an arbitrary four-dimensional triple at
every extreme direction where the first body has a ray touching cone. -/
theorem four_support_at_ray (K : Body 4) (C : Fin 2 → Body 4) (u : Sphere 4)
    (ray : finrank ℝ (Submodule.span ℝ (touchingCone K u.val))=1)
    (ext : u ∈ extremeDirections (Fin.cons K C)) :
    u ∈ (mixedAreaMeasure (Fin.cons K C) : Measure _).support :=
  ray_lifts_support K (ballBody _) C u ray
    (mem_ball_support_of_tail C u (extreme_is_subtuple (Fin.cons K C) (Fin.succEmb _) ext) (ball_support_four C))

end AFEquality
