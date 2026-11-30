/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallEdgeNormal
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Intrinsic PSD and carrier conditions imply quadratic decay of the normal mass. -/

noncomputable section
namespace AFEquality.WallEdge
open Set Filter MeasureTheory Metric TopologicalSpace
open scoped Topology ContDiff

/-- Positivity as a quadratic form on every Borel set. -/
def PlanarPSD (T : Tensor 2) : Prop :=
  ∀ D, MeasurableSet D → ∀ p q : ℝ, 0 ≤ T 0 0 D*p^2+2*T 1 0 D*p*q+T 1 1 D*q^2

/-- A common finite control measure for the three independent coefficients. -/
def control (T : Tensor 2) := (T 0 0).variation + (T 1 0).variation + (T 1 1).variation

instance (T : Tensor 2) : IsFiniteMeasure (control T) := by
  letI := variation_finite (T 0 0)
  letI := variation_finite (T 1 0)
  letI := variation_finite (T 1 1)
  unfold control
  infer_instance

private theorem density_rep {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (S : SignedMeasure X) (bound : S.variation ≤ μ) :
    S = μ.withDensityᵥ (S.rnDeriv μ) := by
  symm
  apply SignedMeasure.withDensityᵥ_rnDeriv_eq
  apply VectorMeasure.AbsolutelyContinuous.mk
  intro D ms z
  rw [Measure.toENNRealVectorMeasure_apply_measurable ms] at z
  have le := (VectorMeasure.enorm_measure_le_variation S D).trans (bound D)
  simpa only [z,nonpos_iff_eq_zero,enorm_eq_zero] using le

/-- PSD holds simultaneously in all real directions for the Radon–Nikodým
densities, even if the tensor is singular with respect to Lebesgue measure. -/
theorem control_psd (T : Tensor 2) (pos : PlanarPSD T) :
    let μ := control T
    let d := fun i j => (T i j).rnDeriv μ
    (T 0 0 = μ.withDensityᵥ (d 0 0)) ∧ (T 1 0 = μ.withDensityᵥ (d 1 0)) ∧
    (T 1 1 = μ.withDensityᵥ (d 1 1)) ∧
    ∀ᵐ x ∂μ, ∀ p q : ℝ, 0 ≤ d 0 0 x*p^2+2*d 1 0 x*p*q+d 1 1 x*q^2 := by
  let μ := control T
  let d (i j : Fin 2) := (T i j).rnDeriv μ
  have ia (i j) : Integrable (d i j) μ := SignedMeasure.integrable_rnDeriv _ _
  have l₀ : (T 0 0).variation ≤ (T 0 0).variation+(T 1 0).variation := le_add_of_nonneg_right bot_le
  have l₁ : (T 1 0).variation ≤ (T 0 0).variation+(T 1 0).variation := le_add_of_nonneg_left bot_le
  have lab : (T 0 0).variation+(T 1 0).variation ≤ μ := le_add_of_nonneg_right bot_le
  have lc : (T 1 1).variation ≤ μ := le_add_of_nonneg_left bot_le
  have ea := density_rep (T 0 0) (l₀.trans lab)
  have eb := density_rep (T 1 0) (l₁.trans lab)
  have ec := density_rep (T 1 1) lc
  refine ⟨ea,eb,ec,?_⟩
  let Q (v : ℝ × ℝ) (x : Space 2) :=
    d 0 0 x * v.1^2 + d 1 0 x * (2*v.1*v.2) + d 1 1 x*v.2^2
  have one (v : ℝ × ℝ) : ∀ᵐ x ∂μ, 0 ≤ Q v x := by
    apply ae_nonneg_of_forall_setIntegral_nonneg
    · exact (((ia 0 0).mul_const _).add ((ia 1 0).mul_const _)).add ((ia 1 1).mul_const _)
    · intro D ms _
      have h := pos D ms v.1 v.2
      rw [ea,eb,ec,withDensityᵥ_apply (ia 0 0) ms,withDensityᵥ_apply (ia 1 0) ms,
        withDensityᵥ_apply (ia 1 1) ms] at h
      unfold Q
      rw [integral_add (f := fun x => d 0 0 x*v.1^2+d 1 0 x*(2*v.1*v.2))
          (((ia 0 0).mul_const (v.1^2)).integrableOn.fun_add ((ia 1 0).mul_const (2*v.1*v.2)).integrableOn)
          ((ia 1 1).mul_const _).integrableOn,
        integral_add ((ia 0 0).mul_const _).integrableOn ((ia 1 0).mul_const _).integrableOn]
      simp only [integral_mul_const]
      linarith only [h]
  obtain ⟨D,count,dense⟩ := exists_countable_dense (ℝ × ℝ)
  filter_upwards [(ae_ball_iff count).2 (fun v _ => one v)] with x hx
  intro p q
  have cont : Continuous (fun v => Q v x) := by unfold Q; fun_prop
  have val : 0 ≤ Q (p,q) x := closure_minimal hx (isClosed_le continuous_const cont) (dense (p,q))
  change 0 ≤ d 0 0 x*p^2+2*d 1 0 x*p*q+d 1 1 x*q^2
  dsimp [Q] at val
  linarith only [val]

/-- Applying the sharp layer bound to a bump equal to one on the corner
ball yields the normal mass estimate required at transverse corners. -/
theorem normal_ball_quadratic (T : Tensor 2) {O : Set (Space 2)} (ho : IsOpen O)
    (div : DivergenceFreeOn T O) (pos : PlanarPSD T) {y : Space 2} (hy : y ∈ O)
    (carried : ∀ i j, (T i j).restrict {x : Space 2 | y 1 ≤ x 1} = T i j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, T 1 1 (ball y r) ≤ C*r^2 := by
  let μ := control T
  let d (i j : Fin 2) := (T i j).rnDeriv μ
  let H := {x : Space 2 | y 1 ≤ x 1}
  have mh : MeasurableSet H := measurableSet_le measurable_const
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  have self (i j) : (T i j).variation.restrict H = (T i j).variation := by
    rw [← VectorMeasure.variation_restrict mh,carried]
  have half : ∀ᵐ x ∂μ, y 1 ≤ x 1 := by
    have rep : μ.restrict H = μ := by simp [μ,control,Measure.restrict_add,self]
    rw [← rep]
    exact ae_restrict_mem mh
  obtain ⟨ea,eb,ec,psd⟩ := control_psd T pos
  obtain ⟨R,hR,within⟩ := Metric.isOpen_iff.mp ho y hy
  let η : ContDiffBump y := ⟨R/4,R/2,by linarith,by linarith⟩
  have test : TestOn O η := ⟨η.contDiff,η.hasCompactSupport,by
    rw [η.tsupport_eq]; exact (closedBall_subset_ball (by change R/2<R; linarith)).trans within⟩
  let Y (x : Space 2) := d 0 0 x*(partialD 0 η x)^2 +
    2*d 1 0 x*partialD 0 η x*partialD 1 η x+d 1 1 x*(partialD 1 η x)^2
  have yp : 0 ≤ᵐ[μ] Y := psd.mono fun x hx => hx _ _
  have cpos : 0 ≤ᵐ[μ] d 1 1 := psd.mono fun x hx => by simpa using hx 0 1
  refine ⟨4*(∫ x, Y x ∂μ),mul_nonneg (by norm_num) (integral_nonneg_of_ae yp),?_⟩
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),
    (gt_mem_nhds η.rIn_pos).filter_mono nhdsWithin_le_nhds] with r hr small
  have lay := normal_layer_integrals μ T (y 1) div half
    (SignedMeasure.integrable_rnDeriv _ _) (SignedMeasure.integrable_rnDeriv _ _)
    (SignedMeasure.integrable_rnDeriv _ _) eb ec psd test hr
  let A := {x : Space 2 | x 1-y 1 ≤ r}
  have inc : ball y r ⊆ A := by
    intro x hx
    have le := PiLp.norm_apply_le (p := 2) (x-y) (1 : Fin 2)
    exact (le_abs_self _).trans ((show |x 1-y 1| ≤ dist x y from le).trans (mem_ball.mp hx).le)
  calc T 1 1 (ball y r) = ∫ x in ball y r, d 1 1 x ∂μ := by
         rw [ec,withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) isOpen_ball.measurableSet]
       _ = ∫ x in ball y r, η x^2*d 1 1 x ∂μ := by
         apply setIntegral_congr_fun isOpen_ball.measurableSet
         intro x hx
         change d 1 1 x = η x^2*d 1 1 x
         rw [η.one_of_mem_closedBall (mem_closedBall.mpr ((mem_ball.mp hx).trans small).le)]
         simp
       _ ≤ ∫ x in A, η x^2*d 1 1 x ∂μ :=
         setIntegral_mono_set lay.1.integrableOn
           (ae_restrict_of_ae (cpos.mono fun x hx => mul_nonneg (sq_nonneg _) hx))
           (ae_of_all _ fun _ => @inc _)
       _ ≤ 4*r^2*(∫ x in A, Y x ∂μ) := lay.2.2
       _ ≤ 4*(∫ x, Y x ∂μ)*r^2 := by
         have upper := setIntegral_le_integral (s := A) lay.2.1 yp
         nlinarith only [mul_le_mul_of_nonneg_left upper (show 0 ≤ 4*r^2 by positivity)]

end AFEquality.WallEdge
