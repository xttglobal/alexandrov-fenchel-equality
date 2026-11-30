/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Approximation
import AFEquality.HomogeneousAtoms
import Mathlib.MeasureTheory.Measure.Support

/-! Coercivity of the mean support for a centered measure with spanning support. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology
variable {n m : ℕ}

def supportMean (μ : Measure (Sphere n)) (K : Body n) : ℝ := ∫ u, sphereSupport K u ∂μ

def centeredSpherical (μ : Measure (Sphere n)) : Prop :=
  ∀ x : Space n, (∫ u : Sphere n, ⟪u.val,x⟫ ∂μ) = 0

def spanningSpherical (μ : Measure (Sphere n)) : Prop :=
  Submodule.span ℝ (((↑) : Sphere n → Space n) '' μ.support) = ⊤

theorem continuous_supportMean (μ : Measure (Sphere n)) [IsFiniteMeasure μ] : Continuous (supportMean μ) :=
  (continuous_sphere_integral μ).comp (lipschitz_sphereSupport n).continuous

theorem supportMean_translate (μ : Measure (Sphere n)) [IsFiniteMeasure μ] (balance : centeredSpherical μ)
    (K : Body n) (z : Space n) : supportMean μ (K+pointBody z) = supportMean μ K := by
  change (∫ u : Sphere n, h (K+pointBody z) u.val ∂μ) = _
  simp only [h_add,h_point]
  have hi : Integrable (fun u : Sphere n => h K u.val) μ :=
    (sphereSupport K).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun u : Sphere n => ⟪u.val,z⟫) μ :=
    (continuous_subtype_val.inner continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add hi hj,balance z,add_zero]
  rfl

theorem supportMean_scale (μ : Measure (Sphere n)) (K : Body n) {r : ℝ} (hr : 0 ≤ r) :
    supportMean μ (r • K) = r * supportMean μ K := by
  change (∫ u : Sphere n, h (r • K) u.val ∂μ) = r * ∫ u : Sphere n, h K u.val ∂μ
  simp only [h_smul hr,integral_const_mul]

private def positiveDot (x : Space n) : C(Sphere n,ℝ) :=
  ⟨fun u => max 0 ⟪u.val,x⟫,continuous_const.max (continuous_subtype_val.inner continuous_const)⟩

private theorem mean_positiveDot_pos (μ : Measure (Sphere n)) [IsFiniteMeasure μ]
    (center : centeredSpherical μ) (span : spanningSpherical μ) (w : Sphere n) :
    0 < ∫ u, positiveDot w.val u ∂μ := by
  by_contra! h
  have nn (u : Sphere n) : 0 ≤ positiveDot w.val u := le_max_left .. 
  have integ := (positiveDot w.val).continuous.integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace _)
  have ze := (integral_eq_zero_iff_of_nonneg nn integ).mp (le_antisymm h (integral_nonneg nn))
  have dot : ∀ᵐ u : Sphere n ∂μ, ⟪u.val,w.val⟫ ≤ 0 := by
    filter_upwards [ze] with u hu
    exact (le_max_right 0 _).trans_eq hu
  have fe : Integrable (fun u : Sphere n => ⟪u.val,w.val⟫) μ :=
    (continuous_subtype_val.inner continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have nd := (integral_eq_zero_iff_of_nonneg_ae (show ∀ᵐ u : Sphere n ∂μ, 0 ≤ -⟪u.val,w.val⟫ from
    dot.mono fun _ h => neg_nonneg.mpr h) fe.neg).mp (by rw [integral_neg,center w.val,neg_zero])
  have zero : ∀ᵐ u : Sphere n ∂μ, ⟪u.val,w.val⟫ = 0 := nd.mono (fun u hu => neg_eq_zero.mp hu)
  have ons := Measure.support_subset_of_isClosed (μ:=μ)
    (isClosed_eq (continuous_subtype_val.inner (continuous_const (y:=w.val))) continuous_const) zero
  let H := LinearMap.ker (innerSL ℝ w.val).toLinearMap
  have le : Submodule.span ℝ (((↑) : Sphere n → Space n) '' μ.support) ≤ H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    exact (real_inner_comm _ _).trans (ons hu)
  rw [span] at le
  have inH : w.val ∈ H := le Submodule.mem_top
  change ⟪w.val,w.val⟫ = 0 at inH
  rw [inner_self_eq_one_of_norm_eq_one (mem_sphere_zero_iff_norm.mp w.property)] at inH
  norm_num at inH

/-- For every body containing the origin, its mean support bounds the norm of every point by
one constant depending only on the original measure. -/
theorem supportMean_coercive (μ : Measure (Sphere (m+2))) [IsFiniteMeasure μ]
    (center : centeredSpherical μ) (span : spanningSpherical μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (K : Body (m+2)), 0 ∈ K → ∀ x ∈ (K : Set (Space (m+2))), c*‖x‖ ≤ supportMean μ K := by
  let E := fun w : Sphere (m+2) => ∫ u, positiveDot w.val u ∂μ
  have cv : Continuous E := by
    apply (continuous_sphere_integral μ).comp
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_const.max ((continuous_subtype_val.comp continuous_snd).inner (continuous_subtype_val.comp continuous_fst))
  have u0 : Sphere (m+2) := ⟨EuclideanSpace.single 0 (1:ℝ),mem_sphere_zero_iff_norm.mpr (by simp)⟩
  obtain ⟨w,_,hw⟩ := isCompact_univ.exists_isMinOn ⟨u0,mem_univ _⟩ cv.continuousOn
  refine ⟨E w,mean_positiveDot_pos μ center span w,?_⟩
  intro K hK x hx
  have non (u : Sphere (m+2)) : 0 ≤ h K u.val := by
    have bound : ⟪u.val,0⟫ ≤ h K u.val := le_support K (innerSL ℝ u.val) hK
    simpa using bound
  by_cases nz : x = 0
  · simpa [nz,supportMean] using integral_nonneg (μ:=μ) non
  let u := SubspaceProduct.unitDirection x nz
  have repr : ‖x‖ • u.val = x := NormedSpace.norm_smul_normalize x
  have cmp (v : Sphere (m+2)) : ‖x‖ * positiveDot u.val v ≤ sphereSupport K v := by
    change ‖x‖*max 0 ⟪v.val,u.val⟫ ≤ h K v.val
    rw [mul_max_of_nonneg _ _ (norm_nonneg _),mul_zero,← real_inner_smul_right,repr]
    exact max_le (non v) (le_support K (innerSL ℝ v.val) hx)
  have int := integral_mono ((positiveDot u.val).continuous.integrable_of_hasCompactSupport
    (μ:=μ) (HasCompactSupport.of_compactSpace _) |>.const_mul ‖x‖)
    ((sphereSupport K).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) cmp
  rw [integral_const_mul] at int
  exact (mul_comm ..).le.trans ((mul_le_mul_of_nonneg_left (hw (mem_univ u)) (norm_nonneg x)).trans int)

end AFEquality
