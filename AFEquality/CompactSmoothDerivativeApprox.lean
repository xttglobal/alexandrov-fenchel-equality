/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Geometry
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Thickening

/-! Compact smooth test functions approximate a compact C¹ test in its first derivative while retaining support in a prescribed open set. -/

noncomputable section
namespace AFEquality
open Set Metric MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped Convolution ContDiff Pointwise Topology
variable {n : ℕ}

theorem compact_smooth_derivative_approx (f : Space n → ℝ) (cf : ContDiff ℝ 1 f)
    (hf : HasCompactSupport f) {D : Set (Space n)} (op : IsOpen D) (sub : tsupport f ⊆ D)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ g : Space n → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ D ∧
      ∀ x, ‖fderiv ℝ g x-fderiv ℝ f x‖ ≤ ε := by
  let E := Space n
  let F := fderiv ℝ f
  have dcont : Continuous F := (cf.fderiv_right (m:=0) (by decide)).continuous
  have uc := (hf.fderiv ℝ).uniformContinuous_of_continuous dcont
  obtain ⟨δ,dpos,close⟩ := Metric.uniformContinuous_iff.mp uc ε ep
  obtain ⟨R,rpos,thick⟩ := hf.exists_cthickening_subset_open op sub
  let r := min R δ
  have rp : 0 < r := lt_min rpos dpos
  let φ : ContDiffBump (0 : Space n) := ⟨r/2,r,half_pos rp,half_lt_self rp⟩
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  let g := (φ.normed volume ⋆[L,volume] f : E → ℝ)
  have cg : HasCompactSupport g := φ.hasCompactSupport_normed.convolution L hf
  refine ⟨g,φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed cf.continuous.locallyIntegrable,cg,?_,?_⟩
  · apply Subset.trans _ thick
    apply closure_minimal _ isClosed_cthickening
    intro z hz
    obtain ⟨y,hy,x,hx,rfl⟩ := support_convolution_subset_swap L hz
    rw [φ.support_normed_eq] at hx
    have d : dist (y+x) y ≤ R := by
      rw [dist_eq_norm,add_sub_cancel_left]
      exact (mem_ball_zero_iff.mp hx).le.trans (min_le_left _ _)
    exact mem_cthickening_of_dist_le _ y _ _ (subset_closure hy) d
  · intro x
    have eq := (hf.hasFDerivAt_convolution_right (μ:=volume) L (φ.continuous_normed (μ:=volume)).locallyIntegrable cf x).fderiv
    have pairing : L.precompR E = (lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ) := by
      ext a l v; rfl
    rw [pairing] at eq
    change ‖fderiv ℝ (φ.normed volume ⋆[L,volume] f) x-F x‖ ≤ ε
    rw [eq,← dist_eq_norm]
    exact φ.dist_normed_convolution_le dcont.aestronglyMeasurable (fun y hy => (close (show dist y x < δ from (show dist y x < r from hy).trans_le (min_le_right _ _))).le)

end AFEquality
