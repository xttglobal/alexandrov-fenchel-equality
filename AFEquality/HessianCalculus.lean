/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.DirectionalHessian
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Product and scalar chain rules for the bilinear Frechet Hessian used in the mixed flux. -/

noncomputable section
namespace AFEquality
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem fderiv_direction (f : E → ℝ) (cf : ContDiff ℝ 2 f) (x v w : E) :
    fderiv ℝ (fun y => fderiv ℝ f y w) x v = actualHessian f x v w := by
  have d := ((cf.fderiv_right (m:=1) (by decide)).differentiable (by decide) x).hasFDerivAt
  have e := (d.clm_apply (hasFDerivAt_const (𝕜:=ℝ) w x)).fderiv
  simpa only [ContinuousLinearMap.zero_apply,ContinuousLinearMap.comp_apply,map_zero,zero_add,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.apply_apply,ContinuousLinearMap.flip_apply,actualHessian,add_zero] using congrArg (fun l : E →L[ℝ] ℝ => l v) e

theorem actualHessian_product (f g : E → ℝ) (cf : ContDiff ℝ 2 f) (cg : ContDiff ℝ 2 g) (x v w : E) :
    actualHessian (fun y => f y*g y) x v w =
      g x*actualHessian f x v w + f x*actualHessian g x v w +
      fderiv ℝ f x w*fderiv ℝ g x v + fderiv ℝ f x v*fderiv ℝ g x w := by
  have df := cf.differentiable (by decide)
  have dg := cg.differentiable (by decide)
  have dfw : Differentiable ℝ (fun y => fderiv ℝ f y w) :=
    ((cf.fderiv_right (m:=1) (by decide)).differentiable (by decide)).clm_apply (differentiable_const w)
  have dgw : Differentiable ℝ (fun y => fderiv ℝ g y w) :=
    ((cg.fderiv_right (m:=1) (by decide)).differentiable (by decide)).clm_apply (differentiable_const w)
  have first : (fun y => fderiv ℝ (fun z => f z*g z) y w) =
      (fun y => f y*(fderiv ℝ g y w) + g y*(fderiv ℝ f y w)) := by
    funext y
    rw [fderiv_fun_mul (df y) (dg y)]
    rfl
  rw [← fderiv_direction _ (cf.mul cg) x v w,first,fderiv_fun_add (f:=fun y => f y*fderiv ℝ g y w) (g:=fun y => g y*fderiv ℝ f y w) ((df.mul dgw) x) ((dg.mul dfw) x),
    fderiv_fun_mul (df x) (dgw x),fderiv_fun_mul (dg x) (dfw x)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    fderiv_direction _ cf,fderiv_direction _ cg]
  ring

theorem actualHessian_comp_scalar (Φ : ℝ → ℝ) (f : E → ℝ) (cΦ : ContDiff ℝ 2 Φ) (cf : ContDiff ℝ 2 f) (x v w : E) :
    actualHessian (fun y => Φ (f y)) x v w = deriv Φ (f x)*actualHessian f x v w +
      deriv (deriv Φ) (f x) * fderiv ℝ f x v * fderiv ℝ f x w := by
  have df := cf.differentiable (by decide)
  have dg := cΦ.differentiable (by decide)
  have dd := (show ContDiff ℝ 1 (deriv Φ) from cΦ.deriv').differentiable (by decide)
  have dfw : Differentiable ℝ (fun y => fderiv ℝ f y w) :=
    ((cf.fderiv_right (m:=1) (by decide)).differentiable (by decide)).clm_apply (differentiable_const w)
  have first : (fun y => fderiv ℝ (fun z => Φ (f z)) y w) =
      fun y => deriv Φ (f y)*fderiv ℝ f y w := by
    funext y
    have eq := ((dg (f y)).hasDerivAt.comp_hasFDerivAt y (df y).hasFDerivAt).fderiv
    exact congrArg (fun l : E →L[ℝ] ℝ => l w) eq
  have eq : fderiv ℝ (fun y => deriv Φ (f y)) x = deriv (deriv Φ) (f x) • fderiv ℝ f x :=
    ((dd (f x)).hasDerivAt.comp_hasFDerivAt x (df x).hasFDerivAt).fderiv
  rw [← fderiv_direction (fun y => Φ (f y)) (cΦ.comp cf) x v w,first,
    fderiv_fun_mul (c:=fun y => deriv Φ (f y)) ((dd.comp df) x) (dfw x),eq]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,fderiv_direction _ cf]
  ring

end AFEquality
