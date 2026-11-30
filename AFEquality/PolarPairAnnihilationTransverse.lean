/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolarPairAnnihilationStress
import AFEquality.PolarPairAnnihilationWeak
import AFEquality.PolarPairAnnihilationBending

/-! The full transverse square block of the smooth-partner pair tensor in
the localized Hessian pencil chart. -/

noncomputable section
namespace AFEquality.Extrusion.PolarPair
open Set MeasureTheory Matrix MixedChartWindow WallEdge

theorem hessMatrix_direction (g : Space 3 → ℝ) (x u : Space 3) :
    form (hessMatrix g x) (fun j => u j) (fun j => u j) = actualHessian g x u u := by
  have basis : ∑ j, u j • coordinateAxis j = u := by
    simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr u
  rw [form_expand]
  symm
  calc
    _ = actualHessian g x (∑ j, u j • coordinateAxis j) (∑ j, u j • coordinateAxis j) := by rw [basis]
    _ = _ := by
      simp only [hessMatrix,component,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,
        smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

variable {Z : Type*} [MeasurableSpace Z] {H : Tensor 3} {O : Set (Space 3)}
    {μ₀ : Measure Z} {X : Z → Space 3} {slope : Z → Vec 2} {E : Z → Mat 2}

theorem RepresentsHessian.transverse_smooth
    (rep : RepresentsHessian H O μ₀ X (fun z => lifted (slope z) (E z)))
    (symmetric : ∀ᵐ z ∂μ₀, (lifted (slope z) (E z))ᵀ = lifted (slope z) (E z))
    (W : MixedChartWindow 3) (i : Fin 4) (f g : W.Entry) (smooth : ContDiff ℝ 2 g.val)
    (op : IsOpen O) (sub : O ⊆ interior W.region) (hess : IsHessianOn H f.val O)
    (w : Space 3 → Vec 2) (label : ∀ᵐ z ∂μ₀, w (X z) = slope z)
    (ζ : Space 3 → ℝ) (a b : Fin 2) (cs : HasCompactSupport ζ) (inside : tsupport ζ ⊆ O)
    (ct : ∀ p q, Continuous (transverseTest ζ w a b p q)) :
    let q := fun z => ζ (X z) * E z a b *
      form (hessMatrix g.val (X z)) (direction (slope z)) (direction (slope z)) / 6
    Integrable q μ₀ ∧ stressTest W i (Fin.cons g (fun _ => f)) (transverseTest ζ w a b) =
      ∫ z, q z ∂μ₀ := by
  let T := transverseTest ζ w a b
  let A := fun z => hessMatrix g.val (X z)
  let M := fun z => lifted (slope z) (E z)
  let d := fun (p q : Fin 3) z => T p q (X z) * cofactorPair (M z) (A z)
    (Pi.single p 1) (Pi.single q 1) / 6
  have supp (p q) : tsupport (T p q) ⊆ tsupport ζ :=
    tsupport_mul_subset_left.trans tsupport_mul_subset_left
  have each (p q : Fin 3) : Integrable (d p q) μ₀ ∧
      (∫ᵛ x, T p q x ∂•(W.coefficient i (Fin.cons g (fun _ => f)) p q)) = ∫ z, d p q z ∂μ₀ :=
    rep.smooth_density symmetric W i f g smooth op sub hess (coordinateAxis p) (coordinateAxis q)
      (ct p q) (cs.of_isClosed_subset (isClosed_tsupport _) (supp p q)) ((supp p q).trans inside)
  have row (p) : Integrable (fun z => ∑ q, d p q z) μ₀ := integrable_finsetSum _ (fun q _ => (each p q).1)
  have eq : (fun z => ∑ p, ∑ q, d p q z) =ᵐ[μ₀] fun z => ζ (X z) * E z a b *
      form (A z) (direction (slope z)) (direction (slope z)) / 6 := by
    filter_upwards [label] with z hz
    have alg := cofactorPair_basis_expansion (M z) (A z) (projection (slope z) a) (projection (slope z) b)
    rw [transverse_cofactor] at alg
    calc
      _ = ζ (X z) * (∑ p, ∑ q, projection (slope z) a p * projection (slope z) b q *
          cofactorPair (M z) (A z) (Pi.single p 1) (Pi.single q 1)) / 6 := by
        simp only [Finset.mul_sum,Finset.sum_div,d,T,transverseTest,hz]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      _ = _ := by rw [alg]; ring
  refine ⟨(integrable_finsetSum _ (fun p _ => row p)).congr eq,?_⟩
  rw [← integral_congr_ae eq,integral_finsetSum _ (fun p _ => row p)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ (fun q _ => (each p q).1)]
  exact Finset.sum_congr rfl fun q _ => (each p q).2

end AFEquality.Extrusion.PolarPair
