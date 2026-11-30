/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Scalar multiplication under the integral for a signed measure with bounded Borel density. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

abbrev scalarPair : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ

theorem scalarPair_flip : scalarPair.flip = scalarPair := by
  ext x y; exact mul_comm _ _

theorem scalar_signed_integral (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) :
    (∫ᵛ x, f x ∂•μ.toSignedMeasure) = ∫ x, f x ∂μ := by
  exact (congrArg (μ.toSignedMeasure.integral f) scalarPair_flip.symm).trans VectorMeasure.integral_toSignedMeasure

/-- Boundedness is pointwise, so the same integrands can be used for every positive part of a signed measure. -/
def BoundedBorel (f : X → ℝ) := Measurable f ∧ ∃ c, ∀ x, ‖f x‖ ≤ c

theorem BoundedBorel.integrable {f : X → ℝ} (hf : BoundedBorel f) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ :=
  Integrable.of_bound hf.1.aestronglyMeasurable hf.2.choose (Filter.Eventually.of_forall hf.2.choose_spec)

theorem BoundedBorel.mul {f g : X → ℝ} (h : BoundedBorel f) (k : BoundedBorel g) : BoundedBorel (fun x => f x*g x) := by
  refine ⟨h.1.mul k.1,h.2.choose*k.2.choose,fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (h.2.choose_spec x) (k.2.choose_spec x) (norm_nonneg _) ((norm_nonneg _).trans (h.2.choose_spec x))

theorem BoundedBorel.signedIntegrable {f : X → ℝ} (hf : BoundedBorel f) (μ : SignedMeasure X) [IsFiniteMeasure μ.variation] :
    μ.Integrable f := hf.integrable _

theorem scalar_density_positive (μ : Measure X) [IsFiniteMeasure μ] (f g : X → ℝ)
    (hf : BoundedBorel f) (hg : BoundedBorel g) :
    (∫ᵛ x, g x ∂•(μ.withDensityᵥ f)) = ∫ x, g x*f x ∂μ := by
  let pos := fun x => ENNReal.ofReal (f x)
  let neg := fun x => ENNReal.ofReal (-f x)
  have fi := hf.integrable μ
  letI : IsFiniteMeasure (μ.withDensity pos) := isFiniteMeasure_withDensity_ofReal fi.2
  letI : IsFiniteMeasure (μ.withDensity neg) := isFiniteMeasure_withDensity_ofReal fi.neg.2
  have iu (ν : Measure X) [IsFiniteMeasure ν] : ν.toSignedMeasure.Integrable g := by
    rw [VectorMeasure.Integrable,Measure.variation_toSignedMeasure]; exact hg.integrable _
  rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part fi,
    VectorMeasure.integral_sub_vectorMeasure (iu (μ.withDensity pos)) (iu (μ.withDensity neg)),
    scalar_signed_integral,scalar_signed_integral]
  rw [integral_withDensity_eq_integral_toReal_smul (hf.1.ennreal_ofReal) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g,
    integral_withDensity_eq_integral_toReal_smul (f:=neg) (by exact (show Measurable (fun x => -f x) from hf.1.neg).ennreal_ofReal) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g]
  have bp (v : X → ℝ) (m : Measurable v) (b : ∀ x, ‖v x‖ ≤ hf.2.choose) :
      BoundedBorel (fun x => (ENNReal.ofReal (v x)).toReal) := by
    refine ⟨m.ennreal_ofReal.ennreal_toReal,hf.2.choose,fun x => ?_⟩
    change ‖(ENNReal.ofReal (v x)).toReal‖ ≤ _
    rw [ENNReal.toReal_ofReal',Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (b x)) ((norm_nonneg _).trans (b x))
  have pb := bp f hf.1 hf.2.choose_spec
  have nb := bp (-f) hf.1.neg (fun x => by simpa using hf.2.choose_spec x)
  change (∫ x, (ENNReal.ofReal (f x)).toReal * g x ∂μ) - (∫ x, (ENNReal.ofReal ((-f) x)).toReal * g x ∂μ) = _
  rw [← integral_sub ((pb.mul hg).integrable μ) ((nb.mul hg).integrable μ)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.neg_apply,ENNReal.toReal_ofReal']
  rcases le_total 0 (f x) with le | le
  · rw [max_eq_left le,max_eq_right (neg_nonpos.mpr le)]; ring
  · rw [max_eq_right le,max_eq_left (neg_nonneg.mpr le)]; ring

theorem variation_finite_scalar_density (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : BoundedBorel f) :
    IsFiniteMeasure (μ.withDensityᵥ f).variation := by
  rw [Measure.variation_withDensityᵥ (hf.integrable μ)]
  exact isFiniteMeasure_withDensity (hf.integrable μ).2.ne

theorem scalar_density_split (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : X → ℝ) (hf : BoundedBorel f) :
    (μ.toSignedMeasure-ν.toSignedMeasure).withDensity f scalarPair =
      μ.withDensityᵥ f - ν.withDensityᵥ f := by
  have fi (η : Measure X) [IsFiniteMeasure η] : η.toSignedMeasure.Integrable f := by
    rw [VectorMeasure.Integrable,Measure.variation_toSignedMeasure]; exact hf.integrable _
  ext D ms
  rw [VectorMeasure.withDensity_apply ((fi μ).sub_vectorMeasure (fi ν)),← VectorMeasure.integral_indicator ms,
    VectorMeasure.integral_sub_vectorMeasure ((fi μ).indicator ms) ((fi ν).indicator ms),scalar_signed_integral,scalar_signed_integral,
    integral_indicator ms,integral_indicator ms,_root_.sub_apply,withDensityᵥ_apply (hf.integrable _) ms,withDensityᵥ_apply (hf.integrable _) ms]

theorem scalar_density_integral (S : SignedMeasure X) (f g : X → ℝ) (hf : BoundedBorel f) (hg : BoundedBorel g) :
    (∫ᵛ x, g x ∂•(S.withDensity f scalarPair)) = ∫ᵛ x, g x*f x ∂•S := by
  let p := S.toJordanDecomposition.posPart
  let q := S.toJordanDecomposition.negPart
  have split : S = p.toSignedMeasure - q.toSignedMeasure := S.toSignedMeasure_toJordanDecomposition.symm
  letI := variation_finite_scalar_density p hf
  letI := variation_finite_scalar_density q hf
  have ig (μ : Measure X) [IsFiniteMeasure μ] : μ.toSignedMeasure.Integrable (fun x => g x*f x) := by
    rw [VectorMeasure.Integrable,Measure.variation_toSignedMeasure]; exact (hg.mul hf).integrable _
  rw [split,scalar_density_split p q f hf,VectorMeasure.integral_sub_vectorMeasure (hg.signedIntegrable _) (hg.signedIntegrable _),
    scalar_density_positive _ _ _ hf hg,scalar_density_positive _ _ _ hf hg,VectorMeasure.integral_sub_vectorMeasure (ig p) (ig q),
    scalar_signed_integral,scalar_signed_integral]

theorem signed_variation_finite (S : SignedMeasure X) : IsFiniteMeasure S.variation := by
  let p := S.toJordanDecomposition.posPart
  let q := S.toJordanDecomposition.negPart
  have split : S = p.toSignedMeasure - q.toSignedMeasure := S.toSignedMeasure_toJordanDecomposition.symm
  have dom : S.variation ≤ p+q := by
    rw [split]
    simpa only [Measure.variation_toSignedMeasure] using
      (VectorMeasure.variation_sub_le (μ:=p.toSignedMeasure) (ν:=q.toSignedMeasure))
  exact isFiniteMeasure_of_le _ dom

end AFEquality
