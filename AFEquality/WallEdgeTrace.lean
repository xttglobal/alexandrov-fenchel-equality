/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.MetricSpace.Thickening

/-! The one-dimensional distributional affinity criterion used on wall edges. -/

noncomputable section
namespace AFEquality.WallEdge
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped Topology ContDiff Convolution

private theorem smoothed_secant (f d dd : ℝ → ℝ) {a b : ℝ}
    (df : ∀ x, HasDerivAt f (d x) x) (ddf : ∀ x, HasDerivAt d (dd x) x)
    (zero : ∀ x ∈ Icc a b, dd x = 0) {z : ℝ} (hz : z ∈ Icc a b) :
    (b-a)*(f z-f a) = (z-a)*(f b-f a) := by
  have dc : Continuous d := continuous_iff_continuousAt.mpr fun x => (ddf x).continuousAt
  have fc : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  have flat := constant_of_has_deriv_right_zero dc.continuousOn (fun x (hx : x ∈ Ico a b) =>
    zero x (mem_Icc_of_Ico hx) ▸ (ddf x).hasDerivWithinAt)
  have affine (x : ℝ) (hx : x ∈ Icc a b) : f x = f a + (x-a)*d a := by
    apply eq_of_has_deriv_right_eq (f' := fun _ => d a) _ _ fc.continuousOn
      ((continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)).continuousOn)
      (by simp) x hx
    · intro y hy
      rw [← flat y (mem_Icc_of_Ico hy)]
      exact (df y).hasDerivWithinAt
    · intro y _
      change HasDerivWithinAt (fun x : ℝ => f a + (x-a)*d a) (d a) (Ici y) y
      simpa only [one_mul, id_eq] using
        ((((hasDerivAt_id y).sub_const a).mul_const (d a)).const_add (f a)).hasDerivWithinAt
  rw [affine z hz,affine b ⟨hz.1.trans hz.2,le_rfl⟩]
  ring

/-- The trace of a continuous function whose distributional second derivative
vanishes agrees with its secant on every closed subinterval of the open set. -/
theorem secant_of_weakSecondZero {I : Set ℝ} (op : IsOpen I) {u : ℝ → ℝ} (cu : Continuous u)
    (weak : ∀ α : ℝ → ℝ, ContDiff ℝ ∞ α → HasCompactSupport α → tsupport α ⊆ I →
      (∫ x, u x * deriv (deriv α) x) = 0)
    {a b z : ℝ} (inside : Icc a b ⊆ I) (hz : z ∈ Icc a b) :
    (b-a)*(u z-u a) = (z-a)*(u b-u a) := by
  obtain ⟨δ,hδ,tube⟩ := isCompact_Icc.exists_cthickening_subset_open op inside
  obtain ⟨r,_,pos,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let bump (i : ℕ) : ContDiffBump (0 : ℝ) := ⟨r i/2,r i,by linarith [pos i],by linarith [pos i]⟩
  let k (i : ℕ) := (bump i).normed volume
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  let f (i : ℕ) := u ⋆[L,volume] k i
  have approx (x : ℝ) : Tendsto (fun i => f i x) atTop (𝓝 (u x)) := by
    have flip : L.flip = L := by ext; exact mul_comm _ _
    have eq (i : ℕ) : f i = k i ⋆[L,volume] u := by
      change u ⋆[L,volume] k i = _
      rw [← convolution_flip (L := L),flip]
    simp_rw [eq]
    exact ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) (φ := bump) lim cu x
  have eq : ∀ᶠ i in atTop, (b-a)*(f i z-f i a) = (z-a)*(f i b-f i a) := by
    filter_upwards [lim.eventually_lt_const hδ] with i hi
    have ck : ContDiff ℝ ∞ (k i) := (bump i).contDiff_normed
    have sk : HasCompactSupport (k i) := (bump i).hasCompactSupport_normed
    have dk := (contDiff_infty_iff_deriv.mp ck).2
    apply smoothed_secant (f i) (u ⋆[L,volume] deriv (k i)) (u ⋆[L,volume] deriv (deriv (k i)))
      (sk.hasDerivAt_convolution_right L cu.locallyIntegrable (ck.of_le (by decide)))
      (sk.deriv.hasDerivAt_convolution_right L cu.locallyIntegrable (dk.of_le (by decide))) _ hz
    intro x hx
    let α (t : ℝ) := k i (x-t)
    have supp : tsupport α ⊆ closedBall x (r i) := by
      apply closure_minimal _ isClosed_closedBall
      intro y hy
      have h : x-y ∈ Function.support (k i) := hy
      rw [show Function.support (k i) = ball 0 (r i) from (bump i).support_normed_eq] at h
      simpa [mem_ball_zero_iff,mem_closedBall,dist_comm y x,Real.dist_eq] using
        (mem_ball_zero_iff.mp h).le
    have act := weak α (ck.comp (contDiff_const.sub contDiff_id))
      ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) supp)
      (supp.trans ((closedBall_subset_closedBall hi.le).trans ((closedBall_subset_cthickening hx δ).trans tube)))
    have de : deriv α = fun t => -deriv (k i) (x-t) := funext fun t => deriv_comp_const_sub _ _ _
    have dde (y : ℝ) : deriv (deriv α) y = deriv (deriv (k i)) (x-y) := by
      rw [de,deriv.fun_neg,deriv_comp_const_sub,neg_neg]
    simpa only [convolution_def, L, lsmul_apply,smul_eq_mul,dde] using act
  exact tendsto_nhds_unique_of_eventuallyEq
    (((approx z).sub (approx a)).const_mul _) (((approx b).sub (approx a)).const_mul _) eq

end AFEquality.WallEdge
