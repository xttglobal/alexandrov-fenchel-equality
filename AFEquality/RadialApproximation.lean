/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MeasureUniqueness
import Mathlib.Topology.UniformSpace.HeineCantor

/-! On the unit sphere, support functions minus constants are uniformly dense.
The approximating body is the closed convex hull of a radial perturbation of a large ball. -/

noncomputable section

namespace AFEquality

open Set MeasureTheory Metric
open scoped RealInnerProductSpace

variable {n : ℕ}

def shiftedSupports (n : ℕ) : Set C(Sphere n, ℝ) :=
  {f | ∃ (K : Body n) (R : ℝ), f = sphereSupport K - ContinuousMap.const _ R}

theorem dense_shiftedSupports (n : ℕ) : Dense (shiftedSupports n) := by
  rw [Metric.dense_iff]
  intro f ε hε
  have he : 0 < ε/2 := by positivity
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) _ he
  let M := ‖f‖
  let A := 4*M/δ^2
  let R := M+A
  have hM : 0 ≤ M := norm_nonneg _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hR (v : Sphere n) : A ≤ R+f v := by
    have hv : -M ≤ f v := f.neg_norm_le_apply v
    dsimp only [R]
    linarith
  let p := fun v : Sphere n => (R+f v) • v.val
  let S := insert 0 (range p)
  have hp : Continuous p := (continuous_const.add f.continuous).smul continuous_subtype_val
  have hc : IsCompact S := (isCompact_range hp).insert _
  let K : Body n := ⟨closure (convexHull ℝ S), (convex_convexHull _ _).closure,
    isCompact_iff_totallyBounded_isComplete.mpr
      ⟨(totallyBounded_convexHull _ hc.totallyBounded).closure,isClosed_closure.isComplete⟩,
    ⟨0,subset_closure (subset_convexHull ℝ S (mem_insert _ _))⟩⟩
  have hu (u : Sphere n) : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have lower (u : Sphere n) : R+f u ≤ h K u.val := by
    have hi := le_support K (innerSL ℝ u.val) (x := p u)
      (subset_closure (subset_convexHull ℝ S (mem_insert_of_mem _ (mem_range_self u))))
    change ⟪u.val,(R+f u) • u.val⟫ ≤ _ at hi
    simpa only [h, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] using hi
  have upper (u : Sphere n) : h K u.val ≤ R+f u+ε/2 := by
    let l := innerSL ℝ u.val
    let b := R+f u+ε/2
    apply (support_le K l).mpr
    change closure (convexHull ℝ S) ⊆ {x | l x ≤ b}
    apply closure_minimal _ (isClosed_le l.continuous continuous_const)
    apply convexHull_min _ (convex_halfSpace_le l.toLinearMap.isLinear b)
    rintro x (hx | ⟨v,rfl⟩)
    · subst x
      simp only [mem_setOf_eq, map_zero, b]
      linarith [hR u]
    · change ⟪u.val, (R+f v) • v.val⟫ ≤ _
      rw [real_inner_smul_right]
      have hdot : ⟪u.val,v.val⟫ ≤ 1 := by simpa [hu] using real_inner_le_norm u.val v.val
      change (R+f v)*⟪u.val,v.val⟫ ≤ R+f u+ε/2
      by_cases close : dist v u < δ
      · have hv := hmod close
        rw [Real.dist_eq, abs_lt] at hv
        have hmul := mul_le_mul_of_nonneg_left hdot (hA.trans (hR v))
        linarith
      · have hdist : δ ≤ ‖u.val-v.val‖ := by
          change δ ≤ dist u.val v.val
          exact (not_lt.mp close).trans_eq (dist_comm v u)
        have hsq := sq_le_sq' (by linarith [norm_nonneg (u.val-v.val)]) hdist
        rw [norm_sub_sq_real, hu, hu] at hsq
        have hgap : δ^2/2 ≤ 1-⟪u.val,v.val⟫ := by linarith
        have hcost := mul_le_mul (hR v) hgap (by positivity) (hA.trans (hR v))
        have hAcost : A * (δ^2/2) = 2*M := by dsimp [A]; field_simp; ring
        rw [hAcost] at hcost
        have hfu : -M ≤ f u := f.neg_norm_le_apply u
        have hfv : f v ≤ M := f.apply_le_norm v
        nlinarith
  refine ⟨sphereSupport K - ContinuousMap.const _ R, ?_, ⟨K,R,rfl⟩⟩
  change dist (sphereSupport K - ContinuousMap.const _ R) f < ε
  apply lt_of_le_of_lt (b := ε/2) _ (by linarith)
  apply (ContinuousMap.dist_le he.le).mpr
  intro u
  rw [Real.dist_eq, abs_le]
  change -(ε/2) ≤ h K u.val - R - f u ∧ h K u.val - R - f u ≤ ε/2
  constructor <;> linarith [lower u,upper u]

/-- Support-function order for two finite measures of equal mass on the sphere forces equality. -/
theorem measure_eq_of_support_integral_le {μ ν : Measure (Sphere n)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (mass : μ.real univ = ν.real univ)
    (leq : ∀ K : Body n, ∫ u, sphereSupport K u ∂μ ≤ ∫ u, sphereSupport K u ∂ν) : μ = ν := by
  let A := fun (f : C(Sphere n, ℝ)) => ∫ u, f u ∂μ
  let B := fun (f : C(Sphere n, ℝ)) => ∫ u, f u ∂ν
  have h : shiftedSupports n ⊆ {f | A f ≤ B f} := by
    rintro _ ⟨K,R,rfl⟩
    change (∫ u, sphereSupport K u - R ∂μ) ≤ ∫ u, sphereSupport K u - R ∂ν
    rw [integral_sub, integral_sub, integral_const, integral_const, mass]
    · exact sub_le_sub_right (leq K) _
    all_goals
      first
      | exact integrable_const _
      | exact (sphereSupport K).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hall (f : C(Sphere n, ℝ)) := closure_minimal h
    (isClosed_le (continuous_sphere_integral μ) (continuous_sphere_integral ν)) ((dense_shiftedSupports n) f)
  apply measure_ext_support
  intro K
  refine le_antisymm (leq K) ?_
  have hh := hall (-sphereSupport K)
  change (∫ u, -sphereSupport K u ∂μ) ≤ ∫ u, -sphereSupport K u ∂ν at hh
  rw [integral_neg,integral_neg] at hh
  exact neg_le_neg_iff.mp hh

end AFEquality
