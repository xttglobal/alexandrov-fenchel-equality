/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CanonicalTensorDivergence
import AFEquality.WallLeafPlanar

/-! An affine weight annihilates the Hessian of a compact test against
any divergence-free symmetric stress. This applies to a one-sided cut. -/

noncomputable section
namespace AFEquality.Extrusion.PlaneFlux
open Set MeasureTheory MixedChartWindow
open scoped Topology

theorem affine_moment {n : ℕ} {D : Set (Space (n+1))}
    (T : Space (n+1) → Space (n+1) → SignedMeasure (Space (n+1))) (sym : ∀ v w, T v w=T w v)
    (div : ColumnDivergenceFree D T) (L : Space (n+1) →L[ℝ] ℝ) (c : ℝ)
    (ζ : Space (n+1) → ℝ) (cf : ContDiff ℝ 2 ζ) (hf : HasCompactSupport ζ) (sub : tsupport ζ ⊆ D) :
    ∑ a : Fin (n+1), ∑ b : Fin (n+1), ∫ᵛ x, (L x+c)*component (actualHessian ζ) a b x
      ∂•(T (coordinateAxis a) (coordinateAxis b)) = 0 := by
  let l := fun x => L x+c
  let S (a b : Fin (n+1)) := T (coordinateAxis a) (coordinateAxis b)
  let g (b : Fin (n+1)) x := fderiv ℝ ζ x (coordinateAxis b)
  have cg (b) : ContDiff ℝ 1 (g b) := (cf.fderiv_right (m:=1) (by decide)).clm_apply contDiff_const
  have hg (b) : HasCompactSupport (g b) := hf.fderiv_apply ℝ _
  have dl (x : Space (n+1)) : HasFDerivAt l L x := L.hasFDerivAt.add_const c
  have dg (a b : Fin (n+1)) (x : Space (n+1)) :
      fderiv ℝ (fun y => l y*g b y) x (coordinateAxis a) =
      l x*component (actualHessian ζ) a b x + L (coordinateAxis a)*g b x := by
    rw [fderiv_fun_mul (dl x).differentiableAt ((cg b).differentiable (by decide) x),(dl x).fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change _*fderiv ℝ (fun z => fderiv ℝ ζ z (coordinateAxis b)) x (coordinateAxis a) + _ = _
    rw [fderiv_direction _ cf]; unfold component; ring
  have integ {f : Space (n+1) → ℝ} (cont : Continuous f) (comp : HasCompactSupport f) (a b : Fin (n+1)) :
      (S a b).Integrable f := by
    letI := signed_variation_finite (S a b)
    exact cont.integrable_of_hasCompactSupport comp
  have row (b : Fin (n+1)) :
      (∑ a, ∫ᵛ x, l x*component (actualHessian ζ) a b x ∂•(S a b)) +
      (∑ a, L (coordinateAxis a)*(∫ᵛ x, g b x ∂•(S a b))) = 0 := by
    have z := div (fun y => l y*g b y) ((L.contDiff.add contDiff_const).mul (cg b)) (hg b).mul_left
      (tsupport_mul_subset_right.trans ((tsupport_fderiv_apply_subset ℝ _).trans sub)) b
    change (∑ a, ∫ᵛ x, fderiv ℝ (fun y => l y*g b y) x (coordinateAxis a) ∂•(S a b)) = 0 at z
    rw [← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl (fun a _ => ?_)) z
    simp_rw [dg]
    have ch : HasCompactSupport (component (actualHessian ζ) a b) :=
      (((hf.fderiv ℝ).fderiv_apply ℝ (coordinateAxis a)).comp_left (g:=fun q : Space (n+1) →L[ℝ] ℝ => q (coordinateAxis b)) rfl)
    rw [VectorMeasure.integral_fun_add
      (f:=fun x => l x*component (actualHessian ζ) a b x)
      (g:=fun x => L (coordinateAxis a)*g b x)
      (integ ((L.continuous.add continuous_const).mul
      (component_continuous (actualHessian_continuous cf) a b)) ch.mul_left a b)
      (integ (continuous_const.mul (cg b).continuous) (hg b).mul_left a b)]
    congr 1
    change _ = ∫ᵛ x, L (coordinateAxis a) • g b x ∂•(S a b)
    rw [VectorMeasure.integral_fun_smul]; rfl
  have cross : (∑ b, ∑ a, L (coordinateAxis a)*(∫ᵛ x, g b x ∂•(S a b))) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a _
    rw [← Finset.mul_sum]
    have zs := div ζ (cf.of_le (by decide)) hf sub a
    change (∑ b, ∫ᵛ x, g b x ∂•(S b a))=0 at zs
    have sy (b : Fin (n+1)) : S a b=S b a := sym _ _
    simp_rw [sy]
    rw [zs,mul_zero]
  have total := Finset.sum_congr (s₁:=Finset.univ) rfl (fun b _ => row b)
  rw [Finset.sum_add_distrib,cross,add_zero,Finset.sum_const_zero] at total
  rw [Finset.sum_comm]
  exact total

end AFEquality.Extrusion.PlaneFlux
