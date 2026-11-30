/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChordHessianKernel
import AFEquality.TraceOperator
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Common finite dominating measure and compact smooth order tests for an
arbitrary three-dimensional signed Hessian. -/

noncomputable section
namespace AFEquality.ChordHessianKernel
open Set MeasureTheory WallEdge
open scoped Topology Manifold ContDiff

def control (H : Tensor 3) : Measure (Space 3) :=
  ∑ i, ∑ j, (H i j).variation

instance (H : Tensor 3) : IsFiniteMeasure (control H) := by
  letI (i j : Fin 3) := variation_finite (H i j)
  unfold control
  infer_instance

theorem control_le (H : Tensor 3) (i j : Fin 3) : (H i j).variation ≤ control H :=
  (Finset.single_le_sum (f := fun j => (H i j).variation) (fun _ _ => bot_le)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, (H i j).variation)
    (fun _ _ => bot_le) (Finset.mem_univ i))

def density (H : Tensor 3) (x : Space 3) (i j : Fin 3) :=
  max (-1:ℝ) (min ((H i j).rnDeriv (control H) x) 1)

theorem density_bounded (H : Tensor 3) (i j : Fin 3) :
    BoundedBorel (fun x => density H x i j) := by
  refine ⟨measurable_const.max ((SignedMeasure.measurable_rnDeriv _ _).min measurable_const),1,fun x => ?_⟩
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem density_rep (H : Tensor 3) (i j : Fin 3) :
    H i j = (control H).withDensityᵥ (fun x => density H x i j) := by
  let S := H i j
  let μ := control H
  let k := S.rnDeriv μ
  have bound (D : Set (Space 3)) : ‖S D‖ₑ ≤ μ D :=
    (VectorMeasure.enorm_measure_le_variation S D).trans (control_le H i j D)
  have rep : μ.withDensityᵥ k = S := by
    apply SignedMeasure.withDensityᵥ_rnDeriv_eq
    apply VectorMeasure.AbsolutelyContinuous.mk
    intro D ms h
    rw [Measure.toENNRealVectorMeasure_apply_measurable ms] at h
    simpa only [h,nonpos_iff_eq_zero,enorm_eq_zero] using bound D
  have bd (D : Set (Space 3)) (ms : MeasurableSet D) :
      |∫ x in D, k x ∂μ| ≤ μ.real D := by
    rw [← withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) ms,rep]
    simpa [Measure.real,Real.norm_eq_abs] using ENNReal.toReal_mono (measure_ne_top μ D) (bound D)
  have ki : Integrable k μ := SignedMeasure.integrable_rnDeriv _ _
  have up : k ≤ᵐ[μ] fun _ => (1:ℝ) := by
    apply ae_le_of_forall_setIntegral_le ki (integrable_const 1)
    intro D ms _
    simp only [setIntegral_const,smul_eq_mul,mul_one]
    exact (abs_le.mp (bd D ms)).2
  have lo : (fun _ => (-1:ℝ)) ≤ᵐ[μ] k := by
    apply ae_le_of_forall_setIntegral_le (integrable_const (-1)) ki
    intro D ms _
    simp only [setIntegral_const,smul_eq_mul,mul_neg,mul_one]
    exact (abs_le.mp (bd D ms)).1
  refine rep.symm.trans (WithDensityᵥEq.congr_ae ?_)
  filter_upwards [lo,up] with x l u
  exact (show max (-1) (min (k x) 1) = k x by rw [min_eq_left u,max_eq_right l]).symm

private theorem cutoff {n : ℕ} {K O : Set (Space n)} (hc : IsCompact K) (ho : IsOpen O)
    (inc : K ⊆ O) : ∃ f : Space n → ℝ, TestOn O f ∧
      (∀ᶠ x in 𝓝ˢ K, f x = 1) ∧ ∀ x, f x ∈ Icc 0 1 := by
  obtain ⟨L,hL,near,sub⟩ := exists_compact_between hc ho inc
  obtain ⟨f,one,vanish,bound⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ, Space n)) (n:=⊤) hc.isClosed near
  have supp : tsupport (f : Space n → ℝ) ⊆ L :=
    closure_minimal (fun x hx => by by_contra out; exact hx (vanish x out)) hL.isClosed
  exact ⟨f,⟨f.contMDiff.contDiff,hL.of_isClosed_subset (isClosed_tsupport _) supp,supp.trans sub⟩,one,bound⟩

theorem measure_le_of_nonneg_tests {n : ℕ} (μ ν : Measure (Space n))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {O : Set (Space n)} (ho : IsOpen O)
    (le : ∀ f, TestOn O f → (∀ x, 0 ≤ f x) → (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν)
    {A : Set (Space n)} (ms : MeasurableSet A) (inc : A ⊆ O) : μ A ≤ ν A := by
  rw [ms.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top μ A),A.measure_eq_iInf_isOpen ν]
  refine iSup₂_le fun K hK => iSup_le fun hc => le_iInf₂ fun U hU => le_iInf fun op => ?_
  obtain ⟨f,hf,oneNear,bound⟩ := cutoff hc (ho.inter op) (subset_inter (hK.trans inc) (hK.trans hU))
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ K) (measure_ne_top ν U)).mp
  change μ.real K ≤ ν.real U
  rw [← integral_indicator_one hc.measurableSet,← integral_indicator_one op.measurableSet]
  calc
    _ ≤ ∫ x, f x ∂μ := by
      apply integral_mono ((integrable_const (1:ℝ)).indicator hc.measurableSet)
        (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1)
      intro x
      by_cases hx : x ∈ K
      · simp [hx,oneNear.self_of_nhdsSet x hx]
      · simpa [hx] using (bound x).1
    _ ≤ ∫ x, f x ∂ν := le f ⟨hf.1,hf.2.1,hf.2.2.trans inter_subset_left⟩ (fun x => (bound x).1)
    _ ≤ _ := by
      apply integral_mono (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1)
        ((integrable_const (1:ℝ)).indicator op.measurableSet)
      intro x
      by_cases hx : x ∈ U
      · simpa [hx] using (bound x).2
      · simp [hx,image_eq_zero_of_notMem_tsupport (fun h => hx (hf.2.2 h).2)]

theorem nonneg_of_tests {n : ℕ} (μ : Measure (Space n)) [IsFiniteMeasure μ]
    {O : Set (Space n)} (ho : IsOpen O) (g : Space n → ℝ) (hg : BoundedBorel g)
    (test : ∀ f, TestOn O f → (∀ x, 0 ≤ f x) → 0 ≤ ∫ x, f x*g x ∂μ) :
    ∀ᵐ x ∂μ.restrict O, 0 ≤ g x := by
  let S : SignedMeasure (Space n) := μ.withDensityᵥ g
  let J := S.toJordanDecomposition
  have dec : S = J.posPart.toSignedMeasure-J.negPart.toSignedMeasure :=
    S.toSignedMeasure_toJordanDecomposition.symm
  have le (f : Space n → ℝ) (hf : TestOn O f) (nn : ∀ x, 0 ≤ f x) :
      (∫ x, f x ∂J.negPart) ≤ ∫ x, f x ∂J.posPart := by
    have fb : BoundedBorel f := ⟨hf.1.continuous.measurable,by
      obtain ⟨C,hC⟩ := hf.2.1.exists_bound_of_continuousOn hf.1.continuous.continuousOn
      exact ⟨max 0 C,fun x => by
        by_cases h : x ∈ tsupport f
        · exact (hC x h).trans (le_max_right ..)
        · simp [image_eq_zero_of_notMem_tsupport h]⟩⟩
    letI := variation_finite J.posPart.toSignedMeasure
    letI := variation_finite J.negPart.toSignedMeasure
    have eq := scalar_density_positive μ g f hg fb
    change (∫ᵛ x, f x ∂•S) = _ at eq
    rw [dec, VectorMeasure.integral_sub_vectorMeasure (fb.signedIntegrable _) (fb.signedIntegrable _),
      scalar_signed_integral,scalar_signed_integral] at eq
    linarith [test f hf nn]
  apply ae_nonneg_restrict_of_forall_setIntegral_nonneg_inter (hg.integrable μ).integrableOn
  intro E hE _
  let A := E ∩ O
  have ms : MeasurableSet A := hE.inter ho.measurableSet
  have ord := measure_le_of_nonneg_tests J.negPart J.posPart ho le ms (A:=A) inter_subset_right
  have ev := congrArg (fun s : SignedMeasure (Space n) => s A) dec
  change μ.withDensityᵥ g A = _ at ev
  rw [withDensityᵥ_apply (hg.integrable μ) ms,_root_.sub_apply,
    Measure.toSignedMeasure_apply_measurable ms,Measure.toSignedMeasure_apply_measurable ms] at ev
  have := ENNReal.toReal_mono (measure_ne_top J.posPart A) ord
  change 0 ≤ ∫ x in A, g x ∂μ
  rw [ev]
  exact sub_nonneg.mpr this

end AFEquality.ChordHessianKernel
