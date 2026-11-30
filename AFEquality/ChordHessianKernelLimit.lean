/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallEdgeTensor
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Weak second derivatives recovered by centered translations of a smooth
test. The underlying scalar weight may be merely integrable. -/

noncomputable section
namespace AFEquality.ChordHessianKernel
open Set MeasureTheory Filter WallEdge
open scoped Topology ContDiff

def dir {n : ℕ} (v : Space n) (f : Space n → ℝ) (x : Space n) :=
  fderiv ℝ f x v

def pairing {n : ℕ} (u f : Space n → ℝ) (v : Space n) (t : ℝ) :=
  ∫ x, u x * f (x+t • v)

private theorem bound_global {n : ℕ} {f : Space n → ℝ} (c : Continuous f)
    (s : HasCompactSupport f) : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := s.exists_bound_of_continuousOn c.continuousOn
  refine ⟨max 0 C, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_right ..)
  · simp [image_eq_zero_of_notMem_tsupport hx]

theorem test_dir {n : ℕ} {O : Set (Space n)} {f : Space n → ℝ}
    (h : TestOn O f) (v : Space n) : TestOn O (dir v f) :=
  ⟨(h.1.fderiv_right (by simp : ∞+1 ≤ ∞)).clm_apply contDiff_const,
   h.2.1.fderiv_apply ℝ _,(tsupport_fderiv_apply_subset ℝ _).trans h.2.2⟩

theorem pairing_deriv {n : ℕ} {O : Set (Space n)} {u f : Space n → ℝ} (iu : Integrable u)
    (h : TestOn O f) (v : Space n) (t : ℝ) :
    HasDerivAt (pairing u f v) (pairing u (dir v f) v t) t := by
  let d := dir v f
  have hd := test_dir h v
  obtain ⟨C,hC⟩ := bound_global h.1.continuous h.2.1
  obtain ⟨B,hB⟩ := bound_global hd.1.continuous hd.2.1
  have ct (s : ℝ) : Continuous (fun x : Space n => x+s • v) := continuous_id.add continuous_const
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s x => u x*f (x+s • v)) (F' := fun s x => u x*d (x+s • v))
    (bound := fun x => ‖u x‖*B) (s := univ) (x₀ := t) univ_mem
    (.of_forall fun s => iu.aestronglyMeasurable.mul ((h.1.continuous.comp (ct s)).aestronglyMeasurable))
    (iu.mul_bdd ((h.1.continuous.comp (ct t)).aestronglyMeasurable) (.of_forall fun x => hC _))
    (iu.aestronglyMeasurable.mul ((hd.1.continuous.comp (ct t)).aestronglyMeasurable))
    (.of_forall fun x s _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
    (iu.norm.mul_const B) (.of_forall fun x s _ => ?_)).2
  have ht := ((hasDerivAt_id' s).smul_const v).const_add x
  have hc := (h.1.differentiable (by simp) (x+s • v)).hasFDerivAt.comp_hasDerivAt s ht
  simpa [d,dir] using hc.const_mul (u x)

theorem center_limit {g d : ℝ → ℝ} {a : ℝ}
    (hd : ∀ t, HasDerivAt g (d t) t) (h₂ : HasDerivAt d a 0) :
    Tendsto (fun t => (g t+g (-t)-2*g 0)/t^2) (𝓝[>] 0) (𝓝 a) := by
  have dneg (t : ℝ) := (hd (-t)).comp t (hasDerivAt_neg t)
  have hn (t : ℝ) : HasDerivAt (fun s => g s+g (-s)-2*g 0) (d t-d (-t)) t := by
    simpa [sub_eq_add_neg] using ((hd t).add (dneg t)).sub_const (2*g 0)
  have dn : HasDerivAt d a (-(0:ℝ)) := by simpa only [neg_zero] using h₂
  have dm : HasDerivAt (fun t => d (-t)) (-a) 0 := by
    simpa only [Function.comp_def,mul_neg_one] using dn.comp 0 (hasDerivAt_neg 0)
  have hh : HasDerivAt (fun t => d t-d (-t)) (2*a) 0 := by
    rw [show 2*a = a-(-a) by ring]
    exact h₂.sub dm
  apply HasDerivAt.lhopital_zero_right_on_Ico (b := 1) zero_lt_one
    (fun x _ => hn x) (g' := fun x => 2*x)
    (fun x _ => by simpa using hasDerivAt_pow 2 x)
    (fun x _ => (hn x).continuousAt.continuousWithinAt) (continuous_pow 2).continuousOn
    (fun x hx => ne_of_gt (by linarith [hx.1])) (by simp; ring) (by norm_num)
  have tr := hh.tendsto_slope_zero_right
  convert tr.div_const 2 using 1
  · funext t; simp [div_eq_mul_inv]; ring
  · ring_nf

theorem pairing_second_limit {n : ℕ} {O : Set (Space n)} {u f : Space n → ℝ}
    (iu : Integrable u) (h : TestOn O f) (v : Space n) :
    Tendsto (fun t => (pairing u f v t+pairing u f v (-t)-2*pairing u f v 0)/t^2)
      (𝓝[>] 0) (𝓝 (∫ x, u x*dir v (dir v f) x)) := by
  simpa only [pairing,zero_smul,add_zero] using
    center_limit (pairing_deriv iu h v) (pairing_deriv iu (test_dir h v) v 0)

end AFEquality.ChordHessianKernel
