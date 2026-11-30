/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Geometry
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Convex.Continuous

/-! Positive convolution smooths finite convex functions while preserving convexity and uniform approximation on compact Euclidean windows. -/

noncomputable section
namespace AFEquality
open Set Metric MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped Convolution ContDiff Topology
variable {n : ℕ}

theorem convexOn_normed_convolution (φ : ContDiffBump (0 : Space n)) (f : Space n → ℝ) (hf : ConvexOn ℝ univ f) :
    ConvexOn ℝ univ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f : Space n → ℝ) := by
  have cf : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have ig (x : Space n) : Integrable (fun t => φ.normed volume t * f (x-t)) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed cf.locallyIntegrable x
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb ab
  simp only [convolution_lsmul,smul_eq_mul]
  rw [← integral_const_mul,← integral_const_mul,← integral_add ((ig x).const_mul a) ((ig y).const_mul b)]
  apply integral_mono (ig _) (((ig x).const_mul a).add ((ig y).const_mul b))
  intro t
  have arg : a • (x-t) + b • (y-t) = a • x+b • y-t := by
    calc
      _ = a • x+b • y-(a+b) • t := by rw [smul_sub,smul_sub,add_smul]; abel
      _ = _ := by rw [ab,one_smul]
  have value := hf.2 (mem_univ (x-t)) (mem_univ (y-t)) ha hb ab
  rw [arg] at value
  have nonneg := φ.nonneg_normed (μ:=volume) (x:=t)
  simpa only [Pi.add_apply,smul_eq_mul,mul_add,mul_left_comm (φ.normed volume t)] using mul_le_mul_of_nonneg_left value nonneg

theorem compact_convex_smooth_approx (f : Space n → ℝ) (cv : ConvexOn ℝ univ f)
    {K : Set (Space n)} (hc : IsCompact K) {ε : ℝ} (pos : 0 < ε) :
    ∃ g : Space n → ℝ, ContDiff ℝ ∞ g ∧ ConvexOn ℝ univ g ∧ ∀ x ∈ K, |g x-f x| ≤ ε := by
  have cf : Continuous f := continuousOn_univ.mp (cv.continuousOn isOpen_univ)
  have hu : UniformContinuousOn f (cthickening 1 K) :=
    hc.cthickening.uniformContinuousOn_of_continuous cf.continuousOn
  obtain ⟨δ,dpos,approx⟩ := Metric.uniformContinuousOn_iff.mp hu ε pos
  let r := min 1 δ
  have rp : 0 < r := lt_min one_pos dpos
  let φ : ContDiffBump (0 : Space n) := ⟨r/2,r,half_pos rp,half_lt_self rp⟩
  let g := (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f : Space n → ℝ)
  refine ⟨g,φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed cf.locallyIntegrable,
    convexOn_normed_convolution φ f cv,?_⟩
  intro x hx
  change dist (g x) (f x) ≤ ε
  apply φ.dist_normed_convolution_le cf.aestronglyMeasurable
  intro y hy
  have d : dist y x < r := hy
  exact (approx y (mem_cthickening_of_dist_le _ x _ _ hx (d.le.trans (min_le_left ..))) x (self_subset_cthickening _ hx)
    (d.trans_le (min_le_right ..))).le

end AFEquality
