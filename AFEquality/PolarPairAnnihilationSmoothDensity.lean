/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolarPairAnnihilationSmooth

/-! Contraction of the Hessian pushforward from the conjugate chart against
the ordinary Hessian of a smooth partner. -/

noncomputable section
namespace AFEquality.Extrusion.PolarPair
open Set MeasureTheory Matrix MixedChartWindow WallEdge
open scoped ContDiff

variable {Z : Type*} [MeasurableSpace Z]

private theorem form_integral {μ₀ : Measure Z} {ρ : Z → ℝ} (M : Z → Mat 3)
    (int : ∀ a b, Integrable (fun z => ρ z * M z a b) μ₀) (u v : Vec 3) :
    Integrable (fun z => ρ z * form (M z) u v) μ₀ ∧
    form (fun a b => ∫ z, ρ z * M z a b ∂μ₀) u v = ∫ z, ρ z * form (M z) u v ∂μ₀ := by
  let t := fun (a b : Fin 3) z => (u a * v b) * (ρ z * M z a b)
  have e (z) : ρ z * form (M z) u v = ∑ a, ∑ b, t a b z := by
    simp only [form_expand,Finset.mul_sum,t]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have it (a b) : Integrable (t a b) μ₀ := (int a b).const_mul _
  have row (a) : Integrable (fun z => ∑ b, t a b z) μ₀ := integrable_finsetSum _ (fun b _ => it a b)
  simp_rw [e]
  refine ⟨integrable_finsetSum _ (fun a _ => row a),?_⟩
  rw [form_expand,integral_finsetSum _ (fun a _ => row a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => it a b)]
  exact Finset.sum_congr rfl fun b _ => (integral_const_mul ..).symm

private theorem cross_axis_rev (u : Space 3) (j : Fin 3) :
    cross (coordinateAxis j) u = -((fun a => u a) ⨯₃ Pi.single j 1) := by
  exact (cross_anticomm _ _).symm

theorem RepresentsHessian.smooth_diagonal_density {H : Tensor 3} {O : Set (Space 3)}
    {μ₀ : Measure Z} {X : Z → Space 3} {M : Z → Mat 3} (rep : RepresentsHessian H O μ₀ X M)
    (W : MixedChartWindow 3) (i : Fin 4) (f g : W.Entry) (smooth : ContDiff ℝ 2 g.val)
    (op : IsOpen O) (sub : O ⊆ interior W.region) (hess : IsHessianOn H f.val O)
    (u : Space 3) {ζ : Space 3 → ℝ} (ct : Continuous ζ) (cs : HasCompactSupport ζ)
    (inside : tsupport ζ ⊆ O) :
    let A := fun z j k => component (actualHessian g.val) j k (X z)
    let d := fun z => ζ (X z) * cofactorPair (M z) (A z) (fun j => u j) (fun j => u j) / 6
    Integrable d μ₀ ∧ (∫ᵛ x, ζ x ∂•(W.mixedHessianTensor i (Fin.cons g (fun _ => f)) u u)) =
      ∫ z, d z ∂μ₀ := by
  dsimp only
  let C := fun j : Fin 3 => (fun a => u a) ⨯₃ Pi.single j 1
  let ψ := fun j k x => ζ x * component (actualHessian g.val) j k x
  let t := fun (j k : Fin 3) z => ψ j k (X z) * form (M z) (C j) (C k) / 6
  have each (j k : Fin 3) := rep.test (ψ j k)
    (ct.mul (component_continuous (actualHessian_continuous smooth) j k)) cs.mul_right
    (tsupport_mul_subset_left.trans inside)
  have val (j k : Fin 3) : testedHessian H (ψ j k) =
      (fun a b => ∫ z, ψ j k (X z) * M z a b ∂μ₀) := by
    funext a b; exact (each j k a b).2
  have fm (j k : Fin 3) := form_integral M (fun a b => (each j k a b).1) (C j) (C k)
  have it (j k) : Integrable (t j k) μ₀ := (fm j k).1.div_const 6
  have row (j) : Integrable (fun z => ∑ k, t j k z) μ₀ := integrable_finsetSum _ (fun k _ => it j k)
  have pt (z) : ζ (X z) * cofactorPair (M z) (fun j k => component (actualHessian g.val) j k (X z))
      (fun j => u j) (fun j => u j) / 6 = ∑ j, ∑ k, t j k z := by
    simp only [cofactorPair,Finset.mul_sum,Finset.sum_div,t,ψ,C]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  simp_rw [pt]
  refine ⟨integrable_finsetSum _ (fun j _ => row j),?_⟩
  rw [smooth_diagonal W i f op sub H hess g smooth u ct cs inside,integral_finsetSum _ (fun j _ => row j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun k _ => it j k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  change form (testedHessian H (ψ j k)) _ _ / 6 = _
  rw [cross_axis_rev,cross_axis_rev,val]
  simp only [form, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  exact ((congrArg (· / (6:ℝ)) (fm j k).2).trans (integral_div ..).symm)

end AFEquality.Extrusion.PolarPair
