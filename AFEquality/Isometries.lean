/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.TouchingProjection
import AFEquality.MeasureUniqueness

/-! Orthogonal changes of coordinates for bodies, their area measures and touching cones. -/

noncomputable section

namespace AFEquality

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace Orthogonal

variable {n : ℕ} (R : Space n ≃ₗᵢ[ℝ] Space n)

def body (K : Body n) : Body n :=
  ⟨R '' (K : Set _), K.convex.linear_image R.toLinearEquiv.toLinearMap,
    K.isCompact.image R.continuous, K.nonempty.image _⟩

def sphere (u : Sphere n) : Sphere n :=
  ⟨R u.val,mem_sphere_zero_iff_norm.mpr ((R.norm_map _).trans (mem_sphere_zero_iff_norm.mp u.property))⟩

theorem continuous_sphere : Continuous (sphere R) :=
  (R.continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem sphere_symm (u : Sphere n) : sphere R.symm (sphere R u) = u :=
  Subtype.ext (R.symm_apply_apply _)

theorem mem_support_map (μ : Measure (Sphere n)) (u : Sphere n) :
    sphere R u ∈ (μ.map (sphere R)).support ↔ u ∈ μ.support := by
  simp only [Measure.support_eq_forall_isOpen,Set.mem_setOf_eq]
  constructor
  · intro h U hu hU
    let V := sphere R.symm ⁻¹' U
    have hV : IsOpen V := hU.preimage (continuous_sphere _)
    have hp := h V (show sphere R u ∈ V by simpa [V] using hu) hV
    rw [Measure.map_apply (continuous_sphere R).measurable hV.measurableSet] at hp
    simpa [V,Set.preimage_preimage,Function.comp_def] using hp
  · intro h U hu hU
    rw [Measure.map_apply (continuous_sphere R).measurable hU.measurableSet]
    exact h _ hu (hU.preimage (continuous_sphere _))

@[simp] theorem body_add (K L : Body n) : body R (K+L) = body R K + body R L :=
  SetLike.coe_injective (Set.image_add R.toLinearEquiv.toLinearMap)

@[simp] theorem body_zero : body R 0 = 0 := by
  apply SetLike.coe_injective
  change R '' {0} = {0}
  simp

@[simp] theorem body_symm (K : Body n) : body R.symm (body R K) = K := by
  apply SetLike.coe_injective
  change R.symm '' (R '' (K : Set _)) = _
  rw [image_image]
  simp

@[simp] theorem body_apply_symm (K : Body n) : body R (body R.symm K) = K :=
  body_symm R.symm K

@[simp] theorem body_ball : body R (ballBody n) = ballBody n := by
  apply SetLike.coe_injective
  change R '' Metric.closedBall 0 1 = Metric.closedBall (0 : Space n) 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa [Metric.mem_closedBall,dist_zero_right] using hy
  · intro hx
    exact ⟨R.symm x,by simpa [Metric.mem_closedBall,dist_zero_right] using hx,R.apply_symm_apply _⟩

theorem support_body (K : Body n) (w : Space n) : h (body R K) (R w) = h K w := by
  change sSup ((innerSL ℝ (R w)) '' (R '' (K : Set _))) = _
  rw [image_image]
  apply congrArg sSup
  exact image_congr fun x _ => R.inner_map_map w x

theorem bodyVolume_body (K : Body n) : bodyVolume (body R K) = bodyVolume K := by
  let e := R.toHomeomorph.toMeasurableEquiv
  have hp : MeasurePreserving e volume volume := R.measurePreserving
  change (volume (e '' (K : Set _))).toReal = _
  rw [MeasurableEquiv.image_eq_preimage_symm, hp.symm.measure_preimage_equiv]
  rfl

private theorem differences_body (L : List (Body n)) (K : Body n) :
    volumeDifferences (L.map (body R)) (body R K) = volumeDifferences L K := by
  induction L generalizing K with
  | nil => exact bodyVolume_body R K
  | cons a as ih =>
    change volumeDifferences (as.map (body R)) (body R K + body R a) -
        volumeDifferences (as.map (body R)) (body R K) = _
    rw [← body_add,ih,ih]
    rfl

theorem mixedVolume_body (D : Fin n → Body n) :
    mixedVolume (body R ∘ D) = mixedVolume D := by
  unfold mixedVolume
  rw [← List.map_ofFn, ← body_zero R, differences_body, body_zero]

theorem touchingCone_body (K : Body n) (u w : Space n) :
    R w ∈ touchingCone (body R K) (R u) ↔ w ∈ touchingCone K u := by
  have face (p x : Space n) : R x ∈ exposedFace (body R K) (R p) ↔ x ∈ exposedFace K p := by
    change (R x ∈ R '' (K : Set _) ∧ _ = _) ↔ _
    simp only [R.injective.mem_set_image,R.inner_map_map,support_body]
    rfl
  have normal (z : Space n) : R z ∈ faceNormalCone (body R K) (R u) ↔ z ∈ faceNormalCone K u := by
    constructor
    · exact fun h x hx => (face _ _).mp (h ((face _ _).mpr hx))
    · intro h y hy
      obtain ⟨x,rfl⟩ := R.surjective y
      exact (face _ _).mpr (h ((face _ _).mp hy))
  simp only [mem_touchingCone_iff,normal,← R.map_smul,← R.map_sub]

theorem area_body {m : ℕ} (R : Space (m+1) ≃ₗᵢ[ℝ] Space (m+1))
    {D : Fin m → Body (m+1)} {μ : Measure (Sphere (m+1))}
    (hμ : IsMixedAreaMeasure D μ) :
    IsMixedAreaMeasure (body R ∘ D) (μ.map (sphere R)) := by
  letI := hμ.1
  refine ⟨inferInstance,fun K => ?_⟩
  rw [integral_map_of_stronglyMeasurable (continuous_sphere R).measurable
    (sphereSupport K).continuous.stronglyMeasurable]
  have hs (u : Sphere _) : sphereSupport K (sphere R u) = sphereSupport (body R.symm K) u := by
    have hh := support_body R (body R.symm K) u.val
    simpa [sphereSupport,sphere] using hh
  simp_rw [hs]
  rw [hμ.2]
  congr 1
  rw [← mixedVolume_body R (Fin.cons (body R.symm K) D)]
  congr 1
  funext i
  exact Fin.cases (by simp) (fun _ => rfl) i

end Orthogonal
end AFEquality
