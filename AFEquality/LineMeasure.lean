/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MeasureUniqueness

/-! In dimension one the mixed area measure has a unit atom at each unit direction. -/

noncomputable section

namespace AFEquality

open Set MeasureTheory
open scoped RealInnerProductSpace

private def pole (s : ℝ) (hs : |s| = 1) : Sphere 1 :=
  ⟨EuclideanSpace.single 0 s, mem_sphere_zero_iff_norm.mpr (by simpa using hs)⟩

def positivePole : Sphere 1 := pole 1 (by norm_num)
def negativePole : Sphere 1 := pole (-1) (by norm_num)

private theorem positive_inner (x : Space 1) : ⟪positivePole.val, x⟫ = x 0 := by
  simp [positivePole, pole, EuclideanSpace.inner_single_left]

private theorem negative_inner (x : Space 1) : ⟪negativePole.val, x⟫ = -x 0 := by
  simp [negativePole, pole, EuclideanSpace.inner_single_left]

theorem bodyVolume_line (K : Body 1) :
    bodyVolume K = sphereSupport K positivePole + sphereSupport K negativePole := by
  let e := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  let a := -h K negativePole.val
  let b := h K positivePole.val
  obtain ⟨x,hx⟩ := exposedFace_nonempty K negativePole.val
  obtain ⟨y,hy⟩ := exposedFace_nonempty K positivePole.val
  have hx' : e x = a := by
    change x 0 = -h K negativePole.val
    have hh := hx.2
    rw [negative_inner] at hh
    linarith
  have hy' : e y = b := by
    change y 0 = h K positivePole.val
    simpa only [positive_inner] using hy.2
  have hle (z : Space 1) (hz : z ∈ K) : e z ∈ Icc a b := by
    have h₁ : ⟪negativePole.val,z⟫ ≤ h K negativePole.val := le_support K (innerSL ℝ negativePole.val) hz
    have h₂ : ⟪positivePole.val,z⟫ ≤ h K positivePole.val := le_support K (innerSL ℝ positivePole.val) hz
    rw [negative_inner] at h₁
    rw [positive_inner] at h₂
    exact ⟨by change -h K negativePole.val ≤ z 0; linarith, h₂⟩
  have hab := (hle x hx.1).2
  rw [hx'] at hab
  let f : Space 1 →ₗ[ℝ] ℝ := EuclideanSpace.projₗ (0 : Fin 1)
  have hconv : Convex ℝ (e '' (K : Set (Space 1))) := K.convex.linear_image f
  have hset : e '' (K : Set (Space 1)) = Icc a b := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact hle z hz
    · rw [← segment_eq_Icc hab]
      exact hconv.segment_subset ⟨x,hx.1,hx'⟩ ⟨y,hy.1,hy'⟩
  have hv := he.symm.measure_preimage_equiv (K : Set _)
  rw [e.preimage_symm, hset, Real.volume_Icc] at hv
  change (volume (K : Set (Space 1))).toReal = _
  rw [← hv, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  change b - (-h K negativePole.val) = b + h K negativePole.val
  ring

def lineAreaMeasure : Measure (Sphere 1) :=
  Measure.dirac positivePole + Measure.dirac negativePole

theorem lineAreaMeasure_represents (C : Fin 0 → Body 1) : IsMixedAreaMeasure C lineAreaMeasure := by
  refine ⟨(inferInstance : IsFiniteMeasure (Measure.dirac positivePole + Measure.dirac negativePole)),
    fun K => ?_⟩
  have he : Fin.cons K C = fun _ : Fin 1 => K := funext (fun j =>
    Fin.cases rfl (fun i => i.elim0) j)
  rw [he, mixedVolume_self, bodyVolume_line]
  simp [lineAreaMeasure, integral_add_measure, integrable_dirac]

end AFEquality
