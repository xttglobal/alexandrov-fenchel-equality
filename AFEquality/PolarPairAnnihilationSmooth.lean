/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolarPairAnnihilationTests
import AFEquality.ChartMassNormalization

/-! The one-smooth-partner mixed cofactor, polarized in the probe and
expressed through the full distributional Hessian of the other entry. -/

noncomputable section
namespace AFEquality.Extrusion.PolarPair
open Set MeasureTheory Matrix WallEdge MixedChartWindow
open scoped ContDiff

def testedHessian (H : Tensor 3) (ζ : Space 3 → ℝ) : Mat 3 :=
  fun a b => ∫ᵛ x, ζ x ∂•(H a b)

theorem form_expand {n : ℕ} (M : Mat n) (u v : Vec n) :
    form M u v = ∑ a, ∑ b, u a * v b * M a b := by
  simp only [form, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem testedHessian_symm {O : Set (Space 3)} (op : IsOpen O) (H : Tensor 3)
    {f : Space 3 → ℝ} (hess : IsHessianOn H f O) {ζ : Space 3 → ℝ} (sub : tsupport ζ ⊆ O) :
    (testedHessian H ζ)ᵀ = testedHessian H ζ := by
  ext a b
  refine continuous_test_of_smooth op _ _ (fun ψ hp => ?_) sub
  rw [hess _ _ ψ hp,hess _ _ ψ hp,partialD_comm hp.1 b a]

theorem form_symm {n : ℕ} {M : Mat n} (sym : Mᵀ = M) (u v : Vec n) :
    form M u v = form M v u := by
  simpa only [form,sym] using dotProduct_transpose_mulVec M u v

private theorem cross_add_left (p q v : Space 3) : cross (p+q) v = cross p v + cross q v := by
  change crossProduct ((fun j => p j) + fun j => q j) _ = _
  rw [map_add,LinearMap.add_apply]; rfl

private theorem swap_outer (W : MixedChartWindow 3) (i : Fin 4) (f g h : W.Entry) :
    W.mass i (Fin.cons f (Fin.cons g (fun _ => h))) =
      W.mass i (Fin.cons h (Fin.cons g (fun _ => f))) := by
  let F : Fin 3 → W.Entry := Fin.cons f (Fin.cons g (fun _ : Fin 1 => h))
  have family : F ∘ Equiv.swap 0 2 = Fin.cons h (Fin.cons g (fun _ : Fin 1 => f)) := by
    funext j; fin_cases j <;> rfl
  exact (family ▸ W.mass_reindex i F (Equiv.swap 0 2)).symm

variable (W : MixedChartWindow 3) (i : Fin 4) (f : W.Entry)
    {O : Set (Space 3)} (op : IsOpen O) (sub : O ⊆ interior W.region)
    (H : Tensor 3) (hess : IsHessianOn H f.val O)

include op sub hess

theorem stress_one_quadratic (v p q : Space 3) {ζ : Space 3 → ℝ}
    (ct : Continuous ζ) (cs : HasCompactSupport ζ) (inside : tsupport ζ ⊆ O) :
    (∫ᵛ x, ζ x ∂•(W.mixedHessianTensor i (Fin.cons (W.rankOneQuadratic v) (fun _ => f)) p q)) =
      form (testedHessian H ζ) (cross p v) (cross q v) / 6 := by
  let T := W.mixedHessianTensor i (Fin.cons (W.rankOneQuadratic v) (fun _ => f))
  let A := testedHessian H ζ
  have sym := testedHessian_symm op H hess inside
  have diag (x : Space 3) : (∫ᵛ z, ζ z ∂•(T x x)) = form A (cross x v) (cross x v)/6 := by
    rw [show T x x = _ from W.mixedHessianTensor_diagonal i _ x,scalar_signed_integral,swap_outer]
    rw [directional_calibration_continuous W i f op sub H hess v x ct cs inside,form_expand]
    have negc : cross v x = -cross x v := by
      exact (cross_anticomm _ _).symm
    simp only [negc, Pi.neg_apply,neg_mul, mul_neg,neg_neg,Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      dsimp [A,testedHessian]; ring
  have eq := diag (p+q)
  have flipped : T q p = T p q := W.mixedHessianTensor_symm i _ q p
  have fd : form A (cross q v) (cross p v) = form A (cross p v) (cross q v) := form_symm sym _ _
  simp only [map_add,LinearMap.add_apply,flipped,
    VectorMeasure.integral_add_vectorMeasure (signed_integrable_test _ ct cs) (signed_integrable_test _ ct cs),
    cross_add_left,form,mulVec_add,add_dotProduct,dotProduct_add] at eq
  change (∫ᵛ x, ζ x ∂•(T p q)) = form A _ _ / 6
  unfold form at diag fd ⊢
  linarith only [eq,diag p,diag q,fd]

theorem smooth_diagonal (g : W.Entry) (smooth : ContDiff ℝ 2 g.val) (u : Space 3)
    {ζ : Space 3 → ℝ} (ct : Continuous ζ) (cs : HasCompactSupport ζ) (inside : tsupport ζ ⊆ O) :
    (∫ᵛ x, ζ x ∂•(W.mixedHessianTensor i (Fin.cons g (fun _ => f)) u u)) =
      ∑ j, ∑ k, form (testedHessian H (fun x => ζ x * component (actualHessian g.val) j k x))
        (cross (coordinateAxis j) u) (cross (coordinateAxis k) u) / 6 := by
  rw [W.mixedHessianTensor_diagonal,scalar_signed_integral,WallLeaf.mass_swap,
    smooth_slot W i _ g smooth ct cs (inside.trans sub)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  exact stress_one_quadratic W i f op sub H hess u _ _
    (ct.mul (component_continuous (actualHessian_continuous smooth) j k)) cs.mul_right
    (tsupport_mul_subset_left.trans inside)

end AFEquality.Extrusion.PolarPair
