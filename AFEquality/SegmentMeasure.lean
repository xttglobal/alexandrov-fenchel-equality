/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Extrusion
import AFEquality.Translations

/-! Pushing a mixed area measure to the equator by inserting a coordinate segment. -/

noncomputable section

namespace AFEquality.Extrusion

open Set MeasureTheory
open scoped RealInnerProductSpace NNReal

variable {n : ℕ}

def insertZero (i : Fin (n+1)) : Space n →ₗ[ℝ] Space (n+1) where
  toFun u := WithLp.toLp 2 (i.insertNth (0 : ℝ) (WithLp.ofLp u))
  map_add' x y := by
    ext j
    rcases eq_or_ne j i with rfl | hne
    · simp
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hne
      simp
  map_smul' a x := by
    ext j
    rcases eq_or_ne j i with rfl | hne
    · simp
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hne
      simp

theorem inner_insertZero (i : Fin (n+1)) (u : Space n) (x : Space (n+1)) :
    ⟪insertZero i u, x⟫ = ⟪u, dropCoordinate i x⟫ := by
  rw [PiLp.inner_apply, Fin.sum_univ_succAbove _ i, PiLp.inner_apply]
  simp [insertZero, dropCoordinate]

theorem drop_insertZero (i : Fin (n+1)) (u : Space n) : dropCoordinate i (insertZero i u) = u := by
  ext j
  simp [dropCoordinate, insertZero]

theorem norm_insertZero (i : Fin (n+1)) (u : Space n) : ‖insertZero i u‖ = ‖u‖ := by
  have hh := inner_insertZero i u (insertZero i u)
  rw [drop_insertZero, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
  nlinarith [norm_nonneg (insertZero i u), norm_nonneg u]

def equator (i : Fin (n+1)) (u : Sphere n) : Sphere (n+1) :=
  ⟨insertZero i u.val, mem_sphere_zero_iff_norm.mpr
    ((norm_insertZero i _).trans (mem_sphere_zero_iff_norm.mp u.property))⟩

theorem continuous_equator (i : Fin (n+1)) : Continuous (equator i) :=
  ((insertZero i).continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _

theorem support_equator (i : Fin (n+1)) (K : Body (n+1)) (u : Sphere n) :
    sphereSupport K (equator i u) = sphereSupport (project i K) u := by
  change sSup ((innerSL ℝ (insertZero i u.val)) '' (K : Set _)) =
    sSup ((innerSL ℝ u.val) '' (dropCoordinate i '' (K : Set _)))
  rw [image_image]
  exact congrArg sSup (image_congr fun x _ => inner_insertZero i u.val x)

/-- With a segment reference, the higher-dimensional measure is the equatorial
pushforward of the projected measure, times the segment length divided by the lower dimension. -/
theorem areaMeasure_axisSegment (i : Fin (n+2)) (r : ℝ≥0) (C : Fin n → Body (n+2))
    {μ : Measure (Sphere (n+1))} (hμ : IsMixedAreaMeasure (project i ∘ C) μ) :
    IsMixedAreaMeasure (Fin.cons (axisSegment i r) C)
      ((r / (n+1 : ℝ≥0)) • μ.map (equator i)) := by
  letI := hμ.1
  refine ⟨inferInstance, fun K => ?_⟩
  rw [integral_smul_nnreal_measure, integral_map_of_stronglyMeasurable
    (continuous_equator i).measurable (sphereSupport K).continuous.stronglyMeasurable]
  simp_rw [support_equator]
  rw [hμ.2]
  change _ = ((n+2 : ℕ) : ℝ) * afVolume K (axisSegment i r) C
  rw [afVolume_comm]
  change _ = ((n+2 : ℕ) : ℝ) * mixedVolume (Fin.cons (axisSegment i r) (Fin.cons K C))
  rw [mixedVolume_axisSegment]
  have hcons : project i ∘ Fin.cons K C = Fin.cons (project i K) (project i ∘ C) := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  rw [hcons]
  simp only [NNReal.smul_def, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one, NNReal.coe_natCast,
    Nat.cast_add, Nat.cast_one, smul_eq_mul]
  field_simp

end AFEquality.Extrusion
