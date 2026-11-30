/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolarPairAnnihilationAlgebra
import AFEquality.WallLeafPlanar
import AFEquality.WallEdgeTensor
import AFEquality.ScalarDensityIntegral

/-! The compact-test form of the transported distributional Hessian. -/

noncomputable section
namespace AFEquality.Extrusion.PolarPair
open Set MeasureTheory WallEdge
open scoped ContDiff

theorem signed_integrable_test {n : ℕ} (μ : SignedMeasure (Space n))
    {ζ : Space n → ℝ} (ct : Continuous ζ) (cs : HasCompactSupport ζ) : μ.Integrable ζ := by
  letI := signed_variation_finite μ
  exact ct.integrable_of_hasCompactSupport cs

theorem continuous_test_of_smooth {n : ℕ} {O : Set (Space n)} (op : IsOpen O)
    (μ ν : SignedMeasure (Space n))
    (eq : ∀ ζ, TestOn O ζ → (∫ᵛ x, ζ x ∂•μ) = ∫ᵛ x, ζ x ∂•ν)
    {ζ : Space n → ℝ} (inside : tsupport ζ ⊆ O) :
    (∫ᵛ x, ζ x ∂•μ) = ∫ᵛ x, ζ x ∂•ν := by
  have zero := WallLeaf.restrict_zero_of_tests (μ-ν) op fun f cf cs sub => by
    rw [VectorMeasure.integral_sub_vectorMeasure (signed_integrable_test μ cf.continuous cs)
      (signed_integrable_test ν cf.continuous cs),eq f ⟨cf,cs,sub⟩,sub_self]
  have re : μ.restrict O = ν.restrict O := by
    ext A ma
    have h := congrArg (fun m : SignedMeasure (Space n) => m A) zero
    simpa only [VectorMeasure.restrict_apply _ op.measurableSet ma,_root_.sub_apply,
      _root_.zero_apply,sub_eq_zero] using h
  have localize (m : SignedMeasure (Space n)) :
      (∫ᵛ x in O, ζ x ∂•m) = ∫ᵛ x, ζ x ∂•m :=
    VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero op.measurableSet
      (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (inside h)))
  rw [← localize μ,← localize ν]
  exact congrArg (fun m : SignedMeasure (Space n) => ∫ᵛ x, ζ x ∂•m) re

variable {Z : Type*} [MeasurableSpace Z]

/-- A chart representation of each entry of the distributional Hessian,
in compact-test form. -/
structure RepresentsHessian (H : Tensor 3) (O : Set (Space 3)) (μ₀ : Measure Z)
    (X : Z → Space 3) (M : Z → Mat 3) : Prop where
  test : ∀ (ζ : Space 3 → ℝ), Continuous ζ → HasCompactSupport ζ → tsupport ζ ⊆ O →
    ∀ a b, Integrable (fun z => ζ (X z) * M z a b) μ₀ ∧
      (∫ᵛ x, ζ x ∂•(H a b)) = ∫ z, ζ (X z) * M z a b ∂μ₀

end AFEquality.Extrusion.PolarPair
