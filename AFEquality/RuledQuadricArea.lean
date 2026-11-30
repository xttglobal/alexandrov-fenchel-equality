/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChartCapGeometry
import AFEquality.LinearImages
import AFEquality.HomogeneousAtoms
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Covariance of the null sets of a mixed area measure under an invertible
linear change of homogeneous coordinates, for the projective change of chart. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set MeasureTheory NormedSpace
open scoped RealInnerProductSpace NNReal ENNReal
variable {n m : ℕ}

def dualBody (L : Space n ≃ₗ[ℝ] Space n) (K : Body n) := linearImage L.toLinearMap.adjoint K

theorem h_dualBody (L : Space n ≃ₗ[ℝ] Space n) (K : Body n) (u : Space n) :
    h (dualBody L K) u = h K (L u) := by
  change sSup ((innerSL ℝ u) '' (L.toLinearMap.adjoint '' (K : Set _))) = _
  rw [image_image]
  exact congrArg sSup (image_congr fun x _ => L.toLinearMap.adjoint_inner_right u x)

private theorem dualBody_inverse (L : Space n ≃ₗ[ℝ] Space n) (K : Body n) :
    dualBody L (dualBody L.symm K) = K := by
  apply SetLike.coe_injective
  change L.toLinearMap.adjoint '' (L.symm.toLinearMap.adjoint '' (K : Set _)) = _
  rw [image_image]
  apply (image_congr (g := id) ?_).trans (image_id _)
  intro x _
  change (L.toLinearMap.adjoint ∘ₗ L.symm.toLinearMap.adjoint) x = x
  rw [← LinearMap.adjoint_comp,LinearEquiv.symm_comp,LinearMap.adjoint_id,LinearMap.id_apply]

private theorem nonzero_ray (L : Space n ≃ₗ[ℝ] Space n) (u : Sphere n) : L u.val ≠ 0 :=
  fun h => by
    have z := L.injective (h.trans L.map_zero.symm)
    simpa [z] using mem_sphere_zero_iff_norm.mp u.property

def ray (L : Space n ≃ₗ[ℝ] Space n) (u : Sphere n) : Sphere n :=
  SubspaceProduct.unitDirection (L u.val) (nonzero_ray L u)

theorem continuous_ray (L : Space n ≃ₗ[ℝ] Space n) : Continuous (ray L) := by
  have c : Continuous (fun u : Sphere n => L u.val) :=
    L.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val
  exact ((c.norm.inv₀ (fun u => norm_ne_zero_iff.mpr (nonzero_ray L u))).smul c).subtype_mk _

theorem ray_inverse (L : Space n ≃ₗ[ℝ] Space n) (u : Sphere n) : ray L.symm (ray L u) = u := by
  apply Subtype.ext
  change normalize (L.symm (‖L u.val‖⁻¹ • L u.val)) = _
  rw [map_smul,L.symm_apply_apply,normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr (nonzero_ray L u))) u.val,
    normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp u.property)]

def rayWeight (L : Space n ≃ₗ[ℝ] Space n) : C(Sphere n,ℝ≥0) :=
  ⟨fun u => ‖L u.val‖₊,(L.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val).nnnorm⟩

private def weighted (L : Space n ≃ₗ[ℝ] Space n) (μ : FiniteMeasure (Sphere n)) : FiniteMeasure (Sphere n) :=
  ⟨μ.toMeasure.withDensity (fun u => (rayWeight L u : ℝ≥0∞)),
    isFiniteMeasure_withDensity ((BoundedContinuousFunction.mkOfCompact (rayWeight L)).lintegral_lt_top_of_nnreal μ.toMeasure).ne⟩

/-- The exact weighted pushforward formula, tested against the support function
of each convex body and using the mixed-volume determinant law. -/
private theorem area_transformation (L : Space (m+1) ≃ₗ[ℝ] Space (m+1)) (C : Fin m → Body (m+1)) :
    (mixedAreaMeasure (dualBody L ∘ C)).toMeasure =
      (Real.toNNReal |LinearMap.det L.toLinearMap.adjoint|) •
        (weighted L.symm (mixedAreaMeasure C)).toMeasure.map (ray L.symm) := by
  apply measure_ext_support
  intro K
  let A := L.toLinearMap.adjoint
  have family : linearImage A ∘ Fin.cons (dualBody L.symm K) C = Fin.cons K (dualBody L ∘ C) :=
    funext fun j => Fin.cases (dualBody_inverse L K) (fun _ => rfl) j
  have test := mixedVolume_linearImage A (Fin.cons (dualBody L.symm K) C)
  rw [family] at test
  rw [integral_smul_nnreal_measure,integral_map (continuous_ray L.symm).aemeasurable
    (sphereSupport K).continuous.aestronglyMeasurable]
  change _ = _ • ∫ u, sphereSupport K (ray L.symm u) ∂((mixedAreaMeasure C).toMeasure.withDensity _)
  rw [integral_withDensity_eq_integral_smul (rayWeight L.symm).continuous.measurable]
  have ieq (u : Sphere (m+1)) : rayWeight L.symm u • sphereSupport K (ray L.symm u) = sphereSupport (dualBody L.symm K) u := by
    change ‖L.symm u.val‖ * h K (normalize (L.symm u.val)) = h (dualBody L.symm K) u.val
    rw [← h_smul_normal K _ (norm_nonneg _),norm_smul_normalize,h_dualBody]
  simp_rw [ieq]
  rw [(mixedAreaMeasure_represents _).2,(mixedAreaMeasure_represents _).2,test]
  change _ = (Real.toNNReal |LinearMap.det A| : ℝ) * _
  rw [Real.coe_toNNReal _ (abs_nonneg _)]
  ring

/-- A null chart region stays null under any invertible change of homogeneous
coordinates. The ray map is the inverse transpose of the body transformation. -/
theorem dualBody_area_null (L : Space (m+1) ≃ₗ[ℝ] Space (m+1)) (C : Fin m → Body (m+1))
    {U : Set (Sphere (m+1))} (meas : MeasurableSet U)
    (zero : (mixedAreaMeasure C).toMeasure ((ray L.symm) ⁻¹' U) = 0) :
    (mixedAreaMeasure (dualBody L ∘ C)).toMeasure U = 0 := by
  rw [area_transformation,Measure.smul_apply,Measure.map_apply (continuous_ray L.symm).measurable meas]
  have h := withDensity_absolutelyContinuous (mixedAreaMeasure C).toMeasure
    (fun u => (rayWeight L.symm u : ℝ≥0∞)) zero
  change _ • ((mixedAreaMeasure C).toMeasure.withDensity _ _) = 0
  rw [h,smul_zero]

end AFEquality.RuledQuadric
