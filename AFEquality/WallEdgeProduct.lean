/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallEdgeTensor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Product tests and Fubini for the tangential Hessian in a planar chart. -/

noncomputable section
namespace AFEquality.WallEdge
open Set MeasureTheory Metric Filter
open scoped Topology ContDiff

def point (s t : ℝ) : Space 2 := EuclideanSpace.single 0 s + EuclideanSpace.single 1 t

@[simp] theorem point_fst (s t : ℝ) : point s t 0 = s := by simp [point,EuclideanSpace.single_apply]
@[simp] theorem point_snd (s t : ℝ) : point s t 1 = t := by simp [point,EuclideanSpace.single_apply]
@[simp] theorem point_coords (x : Space 2) : point (x 0) (x 1) = x := by ext i; fin_cases i <;> simp

theorem continuous_point : Continuous (fun z : ℝ × ℝ => point z.1 z.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (f := fun z : ℝ × ℝ => WithLp.ofLp (point z.1 z.2))
  apply continuous_pi
  intro i
  fin_cases i <;> first | exact continuous_fst | exact continuous_snd | simpa using continuous_fst | simpa using continuous_snd

def rectTest (a b : ℝ → ℝ) (x : Space 2) := a (x 0) * b (x 1)

theorem rectTest_grad (a b : ℝ → ℝ) (ca : Differentiable ℝ a) (cb : Differentiable ℝ b) :
    partialD 0 (rectTest a b) = rectTest (deriv a) b ∧
    partialD 1 (rectTest a b) = rectTest a (deriv b) := by
  let s : Space 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let t : Space 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have d (x : Space 2) := ((ca (s x)).hasDerivAt.comp_hasFDerivAt x s.hasFDerivAt).mul
    ((cb (t x)).hasDerivAt.comp_hasFDerivAt x t.hasFDerivAt)
  have de (x) : fderiv ℝ (rectTest a b) x = _ := (d x).fderiv
  constructor <;> funext x <;> unfold partialD <;> rw [de] <;>
    simp [rectTest,s,t,axis,EuclideanSpace.single_apply,mul_comm]

theorem rectTest_tsupport (a b : ℝ → ℝ) (sa : HasCompactSupport a) (sb : HasCompactSupport b) :
    tsupport (rectTest a b) ⊆ (fun z : ℝ × ℝ => point z.1 z.2) '' (tsupport a ×ˢ tsupport b) := by
  apply closure_minimal _ ((sa.prod sb).image continuous_point).isClosed
  intro x hx
  exact ⟨(x 0,x 1),⟨subset_tsupport a (left_ne_zero_of_mul hx),
    subset_tsupport b (right_ne_zero_of_mul hx)⟩,point_coords x⟩

theorem rectTest_testOn {a b : ℝ → ℝ} (ca : ContDiff ℝ ∞ a) (cb : ContDiff ℝ ∞ b)
    (sa : HasCompactSupport a) (sb : HasCompactSupport b) {O : Set (Space 2)}
    (inside : ∀ s ∈ tsupport a, ∀ t ∈ tsupport b, point s t ∈ O) :
    TestOn O (rectTest a b) := by
  have sub := rectTest_tsupport a b sa sb
  refine ⟨(ca.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
    (cb.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff),
    ((sa.prod sb).image continuous_point).of_isClosed_subset (isClosed_tsupport _) sub,?_⟩
  rintro x hx
  obtain ⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩ := sub hx
  exact inside s hs t ht

theorem planar_integral (f : Space 2 → ℝ) (cf : Continuous f) (sf : HasCompactSupport f) :
    (∫ x, f x) = ∫ t, ∫ s, f (point s t) := by
  let e : Space 2 ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have pres : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  let F (z : ℝ × ℝ) := f (point z.1 z.2)
  have eq (x : Space 2) : F (e x) = f x := congrArg f (point_coords x)
  have iF : Integrable F volume := (pres.integrable_comp_emb e.measurableEmbedding).mp
    (by simpa only [Function.comp_def,eq] using cf.integrable_of_hasCompactSupport (μ := volume) sf)
  calc (∫ x, f x) = ∫ x, F (e x) := integral_congr_ae (ae_of_all _ fun x => (eq x).symm)
       _ = ∫ z, F z := pres.integral_comp' F
       _ = _ := integral_prod_symm F iF

theorem tangent_product_identity {H : Tensor 2} {U : Space 2 → ℝ} {O : Set (Space 2)}
    (hh : IsHessianOn H U O) (cu : Continuous U)
    {a b : ℝ → ℝ} (ca : ContDiff ℝ ∞ a) (cb : ContDiff ℝ ∞ b)
    (sa : HasCompactSupport a) (sb : HasCompactSupport b)
    (inside : ∀ s ∈ tsupport a, ∀ t ∈ tsupport b, point s t ∈ O) :
    (∫ᵛ x, rectTest a b x ∂•(H 0 0)) =
      ∫ t, b t * ∫ s, U (point s t)*deriv (deriv a) s := by
  have htest := rectTest_testOn ca cb sa sb inside
  have da := (contDiff_infty_iff_deriv.mp ca).2
  have dda := (contDiff_infty_iff_deriv.mp da).2
  have d := (rectTest_grad a b (ca.differentiable (by decide)) (cb.differentiable (by decide))).1
  have dd := (rectTest_grad (deriv a) b (da.differentiable (by decide)) (cb.differentiable (by decide))).1
  rw [hh 0 0 _ htest,d,dd]
  have cp := rectTest_testOn dda cb sa.deriv.deriv sb (O := univ) (fun _ _ _ _ => mem_univ _)
  rw [planar_integral (fun x => U x * rectTest (deriv (deriv a)) b x) (cu.mul cp.1.continuous) cp.2.1.mul_left]
  apply integral_congr_ae
  filter_upwards with t
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  simp [rectTest]; ring

theorem continuous_slice_pairing {U : Space 2 → ℝ} (cu : Continuous U) {g : ℝ → ℝ}
    (cg : Continuous g) (sg : HasCompactSupport g) : Continuous (fun t => ∫ s, U (point s t)*g s) := by
  have c := continuous_parametric_integral_of_continuous (μ := volume) (s := tsupport g)
    (f := fun (t s : ℝ) => U (point s t)*g s)
    (((cu.comp continuous_point).comp continuous_swap).mul (cg.comp continuous_snd)) sg
  exact c.congr fun t => setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs =>
    by simp [image_eq_zero_of_notMem_tsupport hs]

end AFEquality.WallEdge
