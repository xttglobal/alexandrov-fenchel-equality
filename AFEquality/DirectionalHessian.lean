/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Geometry
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Convex comparison with a frozen second derivative on a Euclidean neighborhood. -/

noncomputable section
namespace AFEquality
open Set
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev actualHessian (f : E → ℝ) (x : E) := fderiv ℝ (fderiv ℝ f) x

private theorem smooth_line (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x v : E) :
    let l (t : ℝ) := x+t • v
    ∀ t, HasDerivAt (fun t => f (l t)) (fderiv ℝ f (l t) v) t ∧
      HasDerivAt (fun t => fderiv ℝ f (l t) v) (actualHessian f (l t) v v) t := by
  dsimp only
  let l (t : ℝ) := x+t • v
  intro t
  have hl : HasDerivAt l v t := by
    simpa [l] using ((hasDerivAt_id' t).smul_const v).const_add x
  have df : Differentiable ℝ f := hf.differentiable (by decide)
  have dd : Differentiable ℝ (fderiv ℝ f) := (hf.fderiv_right (m:=1) (by decide)).differentiable (by decide)
  have b := (dd (l t)).hasFDerivAt.comp_hasDerivAt t hl
  exact ⟨(df (l t)).hasFDerivAt.comp_hasDerivAt t hl,by simpa [actualHessian,l] using b.clm_apply (hasDerivAt_const t v)⟩

private theorem convex_of_nonnegative_lines (f : E → ℝ) {D : Set E} (hc : Convex ℝ D)
    (der : ∀ x v : E, ∃ a b : ℝ → ℝ, (∀ t, HasDerivAt (fun t : ℝ => f (x+t • v)) (a t) t) ∧
      (∀ t, HasDerivAt a (b t) t) ∧ ∀ t, x+t • v ∈ D → 0 ≤ b t) : ConvexOn ℝ D f := by
  refine ⟨hc,?_⟩
  intro x hx y hy s t hs ht sum
  let v := y-x
  let l (p : ℝ) := x+p • v
  let g (p : ℝ) := f (l p)
  obtain ⟨a,b,da,db,nn⟩ := der x v
  have da_eq : deriv g = a := funext fun z => (da z).deriv
  have cv : ConvexOn ℝ (Icc (0:ℝ) 1) g := by
    apply convexOn_of_deriv2_nonneg' (convex_Icc ..)
    · exact fun z _ => (da z).differentiableAt.differentiableWithinAt
    · rw [da_eq]; exact fun z _ => (db z).differentiableAt.differentiableWithinAt
    · intro z hz
      change 0 ≤ deriv (deriv g) z
      rw [da_eq,(db z).deriv]
      apply nn
      have bound := hc hx hy (show 0 ≤ 1-z by linarith [hz.2]) hz.1 (show 1-z+z=1 by ring)
      convert bound using 1
      dsimp [v]; module
  have e := cv.2 (x:=0) (y:=1) (by simp) (by simp) hs ht sum
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add] at e
  have lt : l t=s • x+t • y := by dsimp [l,v]; rw [show s=1-t by linarith]; module
  simpa [g,lt,l,v] using e

/-- Cone positivity of the Fréchet Hessian implies convexity on any convex set. -/
theorem convexOn_of_actualHessian (f : E → ℝ) (hf : ContDiff ℝ 2 f) {D : Set E} (hc : Convex ℝ D)
    (pos : ∀ x ∈ D, ∀ v, 0 ≤ actualHessian f x v v) : ConvexOn ℝ D f := by
  apply convex_of_nonnegative_lines f hc
  intro x v
  exact ⟨_,_,fun t => (smooth_line f hf x v t).1,fun t => (smooth_line f hf x v t).2,
    fun t z => pos _ z v⟩

def quadraticTest (A : E →L[ℝ] E →L[ℝ] ℝ) (x : E) : ℝ := A x x/2

private theorem quadratic_line (A : E →L[ℝ] E →L[ℝ] ℝ) (x v : E) (t : ℝ) :
    let l (p : ℝ) := x+p • v
    HasDerivAt (fun p => quadraticTest A (l p)) ((A v (l t)+A (l t) v)/2) t ∧
    HasDerivAt (fun p => (A v (l p)+A (l p) v)/2) (A v v) t := by
  let l (p : ℝ) := x+p • v
  have dl : HasDerivAt l v t := by simpa [l] using ((hasDerivAt_id' t).smul_const v).const_add x
  have dA := A.hasFDerivAt.comp_hasDerivAt t dl
  have d1 := (A v).hasFDerivAt.comp_hasDerivAt t dl
  have d2 := dA.clm_apply (hasDerivAt_const t v)
  have h2 : HasDerivAt (fun p => A (l p) v) (A v v) t := by simpa using d2
  have sum := (d1.add h2).div_const 2
  rw [show (A v v + A v v)/2=A v v by ring] at sum
  exact ⟨by simpa [l,quadraticTest,add_comm] using (dA.clm_apply dl).div_const 2,
    sum⟩

/-- Quadratic lower comparison uses the directional second derivatives of the
test function, including when the containing domain is smaller than its support. -/
theorem convexOn_sub_quadraticTest (f : E → ℝ) (hf : ContDiff ℝ 2 f) {D : Set E} (hc : Convex ℝ D)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (lo : ∀ x ∈ D, ∀ v, A v v ≤ actualHessian f x v v) :
    ConvexOn ℝ D (fun x => f x-quadraticTest A x) := by
  apply convex_of_nonnegative_lines _ hc
  intro x v
  refine ⟨_,_,fun t => (smooth_line f hf x v t).1.sub (quadratic_line A x v t).1,
    fun t => (smooth_line f hf x v t).2.sub (quadratic_line A x v t).2,fun t hx => sub_nonneg.mpr (lo _ hx v)⟩

theorem convexOn_quadraticTest_sub (f : E → ℝ) (hf : ContDiff ℝ 2 f) {D : Set E} (hc : Convex ℝ D)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (hi : ∀ x ∈ D, ∀ v, actualHessian f x v v ≤ A v v) :
    ConvexOn ℝ D (fun x => quadraticTest A x-f x) := by
  apply convex_of_nonnegative_lines _ hc
  intro x v
  refine ⟨_,_,fun t => (quadratic_line A x v t).1.sub (smooth_line f hf x v t).1,
    fun t => (quadratic_line A x v t).2.sub (smooth_line f hf x v t).2,fun t hx => sub_nonneg.mpr (hi _ hx v)⟩

/-- Freezing the Hessian at a constant bilinear form with error ε sandwiches the
test function between quadratics in the local convex order. -/
theorem convexOn_quadratic_sandwich (f : E → ℝ) (hf : ContDiff ℝ 2 f) {D : Set E} (hc : Convex ℝ D)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (ε : ℝ) (bound : ∀ x ∈ D, ‖actualHessian f x-A‖ ≤ ε) :
    ConvexOn ℝ D (fun x => f x-quadraticTest (A-ε • innerSL ℝ) x) ∧
    ConvexOn ℝ D (fun x => quadraticTest (A+ε • innerSL ℝ) x-f x) := by
  have e (x) (hx : x ∈ D) (v : E) : |actualHessian f x v v-A v v| ≤ ε*(‖v‖*‖v‖) := by
    have h := (actualHessian f x-A).le_opNorm₂ v v
    rw [mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right (bound x hx) (mul_nonneg (norm_nonneg v) (norm_nonneg v)))
  constructor
  · apply convexOn_sub_quadraticTest f hf hc
    intro x hx v
    have le := (abs_le.mp (e x hx v)).1
    change A v v-ε*⟪v,v⟫ ≤ _
    rw [real_inner_self_eq_norm_sq,pow_two]; linarith
  · apply convexOn_quadraticTest_sub f hf hc
    intro x hx v
    have le := (abs_le.mp (e x hx v)).2
    change _ ≤ A v v + ε*⟪v,v⟫
    rw [real_inner_self_eq_norm_sq,pow_two]; linarith

end AFEquality
