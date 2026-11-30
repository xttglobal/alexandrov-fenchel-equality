/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.LocalMongeAmpereIBP
import AFEquality.AffineChartTests
import AFEquality.CompactSmoothDerivativeApprox

/-! The columns of the chart mixed-Hessian measure are distributionally divergence-free. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {m : ℕ} (W : MixedChartWindow (m+1)) (i : Fin (m+2)) (B : Fin m → W.Entry)

private theorem affine_annihilates (L : Space (m+1) →L[ℝ] ℝ) (c : ℝ) (ζ : Space (m+1) → ℝ)
    (smooth : ContDiff ℝ 2 ζ) (hc : HasCompactSupport ζ) (inc : tsupport ζ ⊆ interior W.region) :
    ∑ a : Fin (m+1), ∑ b : Fin (m+1),
      (∫ᵛ x, (L x+c)*component (actualHessian ζ) a b x ∂•(W.coefficient i B a b)) = 0 := by
  have eq := W.mixed_monge_ampere_integration_by_parts i B (W.affineEntry L c) ζ smooth hc inc
  have zero := Measure.restrict_eq_zero.mpr (W.affine_mass_compact i B L c hc inc)
  have lower := setIntegral_eq_integral_of_forall_compl_eq_zero (μ:=W.mass i (Fin.cons (W.affineEntry L c) B))
    (s:=tsupport ζ) (f:=ζ) (fun _ hx => image_eq_zero_of_notMem_tsupport hx)
  rw [← lower,zero,integral_zero_measure] at eq
  exact eq.symm

theorem smooth_tensor_divergence (ζ : Space (m+1) → ℝ) (smooth : ContDiff ℝ 2 ζ)
    (hc : HasCompactSupport ζ) (inc : tsupport ζ ⊆ interior W.region) (c : Fin (m+1)) :
    ∑ a : Fin (m+1), (∫ᵛ x, fderiv ℝ ζ x (coordinateAxis a) ∂•(W.coefficient i B a c)) = 0 := by
  classical
  let L := innerSL ℝ (coordinateAxis c)
  let P := fun x => (L x)*(ζ x)
  let S := W.coefficient i B
  let grad (a : Fin (m+1)) (x : Space (m+1)) := fderiv ℝ ζ x (coordinateAxis a)
  let H (a b : Fin (m+1)) (x : Space (m+1)) := (L x)*component (actualHessian ζ) a b x
  have cp : ContDiff ℝ 2 P := L.contDiff.mul smooth
  have ck : HasCompactSupport P := hc.mul_left
  have inside : tsupport P ⊆ interior W.region := tsupport_mul_subset_right.trans inc
  have eqP := W.affine_annihilates i B 0 1 P cp ck inside
  have eqζ := W.affine_annihilates i B L 0 ζ smooth hc inc
  simp only [ContinuousLinearMap.zero_apply,zero_add,one_mul] at eqP
  simp only [add_zero] at eqζ
  have scalar (a : Fin (m+1)) : L (coordinateAxis a) = if a=c then 1 else 0 := by
    simp [L,coordinateAxis,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,eq_comm]
  have hessL : actualHessian L=0 := by
    change fderiv ℝ (fderiv ℝ L)=0
    have eq : fderiv ℝ L = fun _ => L := funext (fun _ => L.fderiv)
    rw [eq]; exact fderiv_const _
  have hess (a b : Fin (m+1)) : component (actualHessian P) a b =
      fun x => H a b x+(if b=c then grad a x else 0)+(if a=c then grad b x else 0) := by
    funext x
    change actualHessian P x (coordinateAxis a) (coordinateAxis b) = _
    have zero : actualHessian L x (coordinateAxis a) (coordinateAxis b) = 0 := by rw [hessL]; rfl
    rw [actualHessian_product L ζ L.contDiff smooth,zero,L.fderiv,scalar,scalar]
    dsimp [H,grad,component]
    split_ifs <;> ring
  have ig {f : Space (m+1) → ℝ} (cont : Continuous f) (supp : HasCompactSupport f) (a b : Fin (m+1)) :
      (S a b).Integrable f := by
    letI := signed_variation_finite (S a b)
    exact cont.integrable_of_hasCompactSupport supp
  have gradu (j a b : Fin (m+1)) : (S a b).Integrable (grad j) := ig
    (((smooth.fderiv_right (m:=1) (by decide)).continuous).clm_apply continuous_const) (hc.fderiv_apply ℝ _) a b
  have hessu (a b : Fin (m+1)) : (S a b).Integrable (H a b) := by
    apply ig (L.continuous.mul (component_continuous (actualHessian_continuous smooth) a b)) _ a b
    exact (((hc.fderiv ℝ).fderiv_apply ℝ (coordinateAxis a)).comp_left (g:=fun l : Space (m+1) →L[ℝ] ℝ => l (coordinateAxis b)) rfl).mul_left
  let d (a b : Fin (m+1)) := ∫ᵛ x, grad a x ∂•(S a b)
  have term (a b : Fin (m+1)) :
      (∫ᵛ x, component (actualHessian P) a b x ∂•(S a b)) =
        (∫ᵛ x, H a b x ∂•(S a b))+(if b=c then d a b else 0)+(if a=c then d b a else 0) := by
    let u := fun x => if b=c then grad a x else 0
    let v := fun x => if a=c then grad b x else 0
    have symm : S a b=S b a := W.mixedHessianTensor_symm i B _ _
    have iu : (S a b).Integrable u := by by_cases e : b=c <;> simp [u,e,gradu]
    have iv : (S a b).Integrable v := by by_cases e : a=c <;> simp [v,e,gradu]
    have uval : (∫ᵛ x, u x ∂•S a b) = if b=c then d a b else 0 := by by_cases e : b=c <;> simp [u,e,d]
    have vval : (∫ᵛ x, v x ∂•S a b) = if a=c then d b a else 0 := by
      by_cases e : a=c
      · simp only [v,e,ite_true,d]
        exact congrArg (fun ν => ∫ᵛ x, grad b x ∂•ν) (e ▸ symm)
      · simp [v,e]
    rw [hess]
    change (∫ᵛ x, (H a b x+u x)+v x ∂•S a b) = _
    rw [VectorMeasure.integral_fun_add (f:=fun x => H a b x+u x) ((hessu a b).add iu) iv,
      VectorMeasure.integral_fun_add (hessu a b) iu,uval,vval]
  change ∑ a, ∑ b, (∫ᵛ x, component (actualHessian P) a b x ∂•(S a b)) = 0 at eqP
  simp_rw [term] at eqP
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at eqP
  change ∑ a, ∑ b, (∫ᵛ x, H a b x ∂•(S a b))=0 at eqζ
  have exchange : (∑ a : Fin (m+1), ∑ b : Fin (m+1), if a=c then d b a else 0) = ∑ a, d a c := by
    rw [Finset.sum_comm]; simp
  rw [exchange] at eqP
  change ∑ a, d a c=0
  linarith only [eqP,eqζ]

/-- Distributional divergence in every column, tested by arbitrary C¹ compact fields. -/
theorem canonical_tensor_divergence {D : Set (Space (m+1))} (op : IsOpen D) (inside : D ⊆ interior W.region) :
    ColumnDivergenceFree D (fun v w => W.mixedHessianTensor i B v w) := by
  intro f h cf sub b
  let S := fun a : Fin (m+1) => W.coefficient i B a b
  let derivSum (F : Space (m+1) → ℝ) := ∑ a : Fin (m+1), ∫ᵛ x, fderiv ℝ F x (coordinateAxis a) ∂•(S a)
  change derivSum f = 0
  let c := ∑ a : Fin (m+1), (S a).variation.real univ
  have cp : 0 ≤ c := Finset.sum_nonneg (fun _ _ => measureReal_nonneg)
  have bound (ε : ℝ) (ep : 0 < ε) : |derivSum f| ≤ ε*c := by
    obtain ⟨F,hF,cF,subF,close⟩ := compact_smooth_derivative_approx f h cf op sub ep
    have zero : derivSum F=0 := W.smooth_tensor_divergence i B F (hF.of_le (by decide)) cF (subF.trans inside) b
    have I (V : Space (m+1) → ℝ) (hs : ContDiff ℝ 1 V) (ct : HasCompactSupport V) (a : Fin (m+1)) :
        (S a).Integrable (fun x => fderiv ℝ V x (coordinateAxis a)) :=
      ((hs.fderiv_right (m:=0) (by decide)).continuous.clm_apply continuous_const).integrable_of_hasCompactSupport (ct.fderiv_apply ℝ _)
    have term (a : Fin (m+1)) :
        |(∫ᵛ x, fderiv ℝ f x (coordinateAxis a) ∂•(S a))-
          (∫ᵛ x, fderiv ℝ F x (coordinateAxis a) ∂•(S a))| ≤ ε*(S a).variation.real univ := by
      rw [← VectorMeasure.integral_fun_sub (I f h cf a) (I F (hF.of_le (by decide)) cF a)]
      have point (x) : ‖fderiv ℝ f x (coordinateAxis a) - fderiv ℝ F x (coordinateAxis a)‖ ≤ ε := by
        have e := (fderiv ℝ F x - fderiv ℝ f x).le_opNorm (coordinateAxis a)
        have unit : ‖coordinateAxis a‖=1 := by simp [coordinateAxis]
        rw [unit,mul_one] at e
        rw [norm_sub_rev]
        exact e.trans (close x)
      have est := VectorMeasure.norm_integral_le_of_norm_le_const (B:=scalarPair) (μ:=S a) (Filter.Eventually.of_forall point)
      simpa [ContinuousLinearMap.opNorm_lsmul,Real.norm_eq_abs,scalarPair] using est
    rw [← sub_zero (derivSum f),← zero]
    change |(∑ a, _)-(∑ a, _)| ≤ _
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun a _ => term a).trans_eq (Finset.mul_sum ..).symm)
  by_contra ne
  have pos : 0 < |derivSum f| := abs_pos.mpr ne
  have cpos : 0 < c+1 := by linarith
  have e := bound (|derivSum f|/(c+1)) (div_pos pos cpos)
  rw [div_mul_eq_mul_div,le_div_iff₀ cpos] at e
  nlinarith only [e,pos]

end AFEquality.Extrusion.MixedChartWindow
