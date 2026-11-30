/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ProjectionChoice
import AFEquality.Isometries
import AFEquality.BallLift
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Projection of extreme directions and the lower support inclusion for the ball in dimension five. -/

noncomputable section

namespace AFEquality

open MeasureTheory Set Extrusion
open scoped RealInnerProductSpace

theorem insert_drop_of_zero {m : ℕ} (i : Fin (m+1)) (x : Space (m+1)) (hi : x i = 0) :
    insertZero i (dropCoordinate i x) = x := by
  ext j
  rcases eq_or_ne j i with rfl | h
  · simpa [insertZero] using hi.symm
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
    simp [insertZero,dropCoordinate]

/-- A hyperplane through an extreme direction on which the projected tuple stays extreme.
Orthogonal coordinates identify the selected hyperplane with the standard equator; the
exposed direction remains extreme for the projected bodies. -/
theorem exists_extreme_projection {n : ℕ} (C : Fin n → Body (n+2)) (u : Sphere (n+2))
    (hu : u ∈ extremeDirections C) :
    ∃ (R : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (w : Sphere (n+1)),
      equator 0 w = Orthogonal.sphere R u ∧
        w ∈ extremeDirections (project 0 ∘ Orthogonal.body R ∘ C) := by
  classical
  obtain ⟨v,huv,hd⟩ := exists_extreme_hyperplane C u hu
  let e := EuclideanSpace.single (0 : Fin (n+2)) (1 : ℝ)
  let R := Submodule.reflection (ℝ ∙ (v.val-e))ᗮ
  have hR : R v.val = e := by apply Submodule.reflection_sub; simp [e]
  have coordinate (x : Space (n+2)) : (R x) 0 = ⟪v.val,x⟫ := by
    rw [← R.inner_map_map v.val x,hR]
    simp [e,EuclideanSpace.inner_single_left]
  have hu0 : (R u.val) 0 = 0 := by rw [coordinate,real_inner_comm,huv]
  let z := dropCoordinate 0 (R u.val)
  have hzu : insertZero 0 z = R u.val := insert_drop_of_zero _ _ hu0
  have hzn : ‖z‖ = 1 := by
    rw [← norm_insertZero 0,hzu,R.norm_map]
    exact mem_sphere_zero_iff_norm.mp u.property
  let w : Sphere (n+1) := ⟨z,mem_sphere_zero_iff_norm.mpr hzn⟩
  refine ⟨R,w,Subtype.ext hzu,?_⟩
  let D := project 0 ∘ Orthogonal.body R ∘ C
  let f := R.symm.toLinearEquiv.toLinearMap.comp (insertZero (0 : Fin (n+2)))
  have hf : Function.Injective f := by
    apply R.symm.injective.comp
    exact (show Function.LeftInverse (dropCoordinate 0) (insertZero (0 : Fin (n+2))) from
      drop_insertZero 0).injective
  intro I hI
  let K := ∑ i ∈ I, C i
  let A := Submodule.span ℝ (touchingCone (∑ i ∈ I, D i) w.val)
  let T := Submodule.span ℝ (touchingCone K u.val)
  have hsum : (∑ i ∈ I, D i) = project 0 (Orthogonal.body R K) := by
    let F : Body (n+2) →+ Body (n+1) :=
      ⟨⟨fun K => project 0 (Orthogonal.body R K),by simp⟩,by simp [project_add]⟩
    exact (map_sum F C I).symm
  have hmap : A.map f ≤ T ⊓ (ℝ ∙ v.val)ᗮ := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    intro x hx
    have hzx : insertZero 0 x ∈ touchingCone (Orthogonal.body R K) (R u.val) := by
      rw [hsum,touchingCone_project] at hx
      change insertZero 0 x ∈ touchingCone (Orthogonal.body R K) (insertZero 0 z) at hx
      rwa [hzu] at hx
    have htx : f x ∈ touchingCone K u.val := by
      apply (Orthogonal.touchingCone_body R K u.val (f x)).mp
      simpa [f] using hzx
    refine ⟨Submodule.subset_span htx,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_⟩
    rw [← coordinate]
    simp [f,insertZero]
  have rank := Submodule.finrank_mono hmap
  rw [← (Submodule.equivMapOfInjective f hf A).finrank_eq] at rank
  have hdim := A.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace,Fintype.card_fin] at hdim
  have bound : Module.finrank ℝ (T ⊓ (ℝ ∙ v.val)ᗮ : Submodule ℝ (Space (n+2))) + I.card ≤ n+1 := hd I hI
  change I.card ≤ Module.finrank ℝ Aᗮ
  omega

/-- The lower support inclusion for the ball and three arbitrary bodies in dimension five
follows from the four-dimensional support identity and existence of the mixed area measures
in the free slot. -/
theorem lower_ball_five_of_schneider_four (lower : SchneiderFour) (C : Fin 3 → Body 5)
    (μ : Body 5 → Measure (Sphere 5)) (area : ∀ K, IsMixedAreaMeasure (Fin.cons K C) (μ K)) :
    closure (extremeDirections (Fin.cons (ballBody 5) C)) ⊆ (μ (ballBody 5)).support := by
  rw [extremeDirections_cons_ball C (by decide)]
  apply closure_minimal _ Measure.isClosed_support
  intro u hu
  obtain ⟨R,w,hw,hproj⟩ := exists_extreme_projection C u hu
  let D := Orthogonal.body R ∘ C
  let ν (P : Body 5) := (μ (Orthogonal.body R.symm P)).map (Orthogonal.sphere R)
  have hν (P : Body 5) : IsMixedAreaMeasure (Fin.cons P D) (ν P) := by
    have he : Orthogonal.body R ∘ Fin.cons (Orthogonal.body R.symm P) C = Fin.cons P D := by
      funext j
      exact Fin.cases (by simp) (fun _ => rfl) j
    exact he ▸ Orthogonal.area_body R (area (Orthogonal.body R.symm P))
  have hp := equatorial_extreme_four_to_five lower 0 D ν hν
    (mem_image_of_mem (equator 0) (subset_closure hproj))
  rw [hw] at hp
  apply (Orthogonal.mem_support_map R _ u).mp
  simpa [ν] using hp

end AFEquality
