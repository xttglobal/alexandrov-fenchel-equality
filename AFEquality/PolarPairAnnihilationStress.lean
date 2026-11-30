/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolarPairAnnihilationBilinear
import AFEquality.PolarPairAnnihilationSmoothDensity

/-! Polarization of the smooth-partner density, before applying the variable
chord projection. -/

noncomputable section
namespace AFEquality.Extrusion.PolarPair
open Set MeasureTheory Matrix WallEdge MixedChartWindow

def hessMatrix (g : Space 3 → ℝ) (x : Space 3) : Mat 3 :=
  fun j k => component (actualHessian g) j k x

theorem hessMatrix_symm {g : Space 3 → ℝ} (smooth : ContDiff ℝ 2 g) (x : Space 3) :
    (hessMatrix g x)ᵀ = hessMatrix g x := by
  ext a b
  exact smooth.contDiffAt.isSymmSndFDerivAt (by simp) _ _

variable {Z : Type*} [MeasurableSpace Z] {H : Tensor 3} {O : Set (Space 3)}
    {μ₀ : Measure Z} {X : Z → Space 3} {M : Z → Mat 3}

theorem RepresentsHessian.smooth_density (rep : RepresentsHessian H O μ₀ X M)
    (symmetric : ∀ᵐ z ∂μ₀, (M z)ᵀ = M z)
    (W : MixedChartWindow 3) (i : Fin 4) (f g : W.Entry) (smooth : ContDiff ℝ 2 g.val)
    (op : IsOpen O) (sub : O ⊆ interior W.region) (hess : IsHessianOn H f.val O)
    (p q : Space 3) {ζ : Space 3 → ℝ} (ct : Continuous ζ) (cs : HasCompactSupport ζ)
    (inside : tsupport ζ ⊆ O) :
    let d := fun z => ζ (X z) * cofactorPair (M z) (hessMatrix g.val (X z))
      (fun j => p j) (fun j => q j) / 6
    Integrable d μ₀ ∧ (∫ᵛ x, ζ x ∂•(W.mixedHessianTensor i (Fin.cons g (fun _ => f)) p q)) =
      ∫ z, d z ∂μ₀ := by
  let L := fun z => cofactorPairMap (M z) (hessMatrix g.val (X z))
  let D := fun (p q : Space 3) z => ζ (X z) * L z (fun j => p j) (fun j => q j) / 6
  let S := W.mixedHessianTensor i (Fin.cons g (fun _ => f))
  have diag (v) : Integrable (D v v) μ₀ ∧ (∫ᵛ x, ζ x ∂•(S v v)) = ∫ z, D v v z ∂μ₀ :=
    rep.smooth_diagonal_density W i f g smooth op sub hess v ct cs inside
  let e := fun z => (D (p+q) (p+q) z - D p p z - D q q z) / 2
  have ie : Integrable e μ₀ := (((diag _).1.sub (diag p).1).sub (diag q).1).div_const _
  have eq : e =ᵐ[μ₀] D p q := by
    filter_upwards [symmetric] with z hz
    have swap : L z (fun j => q j) (fun j => p j) = L z (fun j => p j) (fun j => q j) :=
      cofactorPair_symm hz (hessMatrix_symm smooth _) _ _
    change (ζ (X z) * L z ((fun j => p j) + fun j => q j) ((fun j => p j) + fun j => q j) / 6 -
      D p p z - D q q z) / 2 = D p q z
    simp only [map_add,LinearMap.add_apply,swap,D]
    ring
  change Integrable (D p q) μ₀ ∧ (∫ᵛ x, ζ x ∂•(S p q)) = ∫ z, D p q z ∂μ₀
  refine ⟨ie.congr eq,?_⟩
  have swap := W.mixedHessianTensor_symm i (Fin.cons g (fun _ => f)) q p
  change S q p = S p q at swap
  have plus := (diag (p+q)).2
  simp only [map_add,LinearMap.add_apply,swap,
    VectorMeasure.integral_add_vectorMeasure (signed_integrable_test _ ct cs) (signed_integrable_test _ ct cs)] at plus
  rw [← integral_congr_ae eq]
  dsimp [e]
  rw [integral_div]
  have ip : Integrable (fun z => D (p+q) (p+q) z - D p p z) μ₀ :=
    (diag (p+q)).1.sub (diag p).1
  rw [integral_sub ip (diag q).1,integral_sub (diag (p+q)).1 (diag p).1]
  linarith only [plus,(diag p).2,(diag q).2]

end AFEquality.Extrusion.PolarPair
