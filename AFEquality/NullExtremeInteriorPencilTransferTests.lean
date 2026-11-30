/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChordHessianKernelDensity

/-! Equality of integrable signed densities on smooth chart tests extends to every bounded Borel weight supported in the chart. -/

noncomputable section
namespace AFEquality.NullExtremeInterior.PencilTransfer
open Set MeasureTheory WallEdge
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

private def posMass (μ : Measure X) (d : X → ℝ) := μ.withDensity (fun x => ENNReal.ofReal (d x))

private theorem finite_posMass {μ : Measure X} {d : X → ℝ} (h : Integrable d μ) : IsFiniteMeasure (posMass μ d) :=
  isFiniteMeasure_withDensity_ofReal h.2

private theorem integral_split {μ : Measure X} {d g : X → ℝ} (md : Measurable d) (id : Integrable d μ)
    (bg : BoundedBorel g) : (∫ x, g x*d x ∂μ) = (∫ x, g x ∂posMass μ d) - ∫ x, g x ∂posMass μ (-d) := by
  unfold posMass
  rw [integral_withDensity_eq_integral_toReal_smul md.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul md.neg.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal',Pi.neg_apply,smul_eq_mul]
  have upper (f : X → ℝ) (i : Integrable f μ) : Integrable (fun x => max (f x) 0*g x) μ := by
    exact (i.sup (integrable_zero _ _ _)).mul_bdd bg.1.aestronglyMeasurable (ae_of_all _ bg.2.choose_spec)
  rw [← integral_sub (upper d id) (upper (fun x => -d x) id.neg)]
  apply integral_congr_ae
  filter_upwards with x
  rcases le_total 0 (d x) with h | h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring

theorem test_bounded {m : ℕ} {O : Set (Space m)} {f : Space m → ℝ} (t : TestOn O f) : BoundedBorel f := by
  refine ⟨t.1.continuous.measurable,?_⟩
  obtain ⟨C,hC⟩ := t.2.1.exists_bound_of_continuousOn t.1.continuous.continuousOn
  refine ⟨max 0 C,fun x => ?_⟩
  by_cases h : x∈tsupport f
  · exact (hC x h).trans (le_max_right ..)
  · simp [image_eq_zero_of_notMem_tsupport h]

theorem bounded_comp {Z : Type*} [MeasurableSpace Z] {g : Z → ℝ} (h : BoundedBorel g)
    {T : X → Z} (m : Measurable T) : BoundedBorel (g ∘ T) :=
  ⟨h.1.comp m,h.2.imp fun _ hb x => hb (T x)⟩

theorem extend_chart_tests {m : ℕ} {O : Set (Space m)} (op : IsOpen O) (γ : Measure X) (τ : Measure (Space m))
    (T : X → Space m) (mt : Measurable T) (d : X → ℝ) (D : Space m → ℝ)
    (md : Measurable d) (mD : Measurable D) (id : Integrable d γ) (iD : Integrable D τ)
    (tested : ∀ ζ, TestOn O ζ → (∫ z, ζ (T z)*d z ∂γ) = ∫ x, ζ x*D x ∂τ)
    (g : Space m → ℝ) (bg : BoundedBorel g) (off : ∀ x, x∉O → g x=0) :
    (∫ z, g (T z)*d z ∂γ) = ∫ x, g x*D x ∂τ := by
  let p := (posMass γ d).map T
  let n := (posMass γ (-d)).map T
  let P := posMass τ D
  let N := posMass τ (-D)
  letI := finite_posMass id
  letI := finite_posMass id.neg
  letI : IsFiniteMeasure P := finite_posMass iD
  letI : IsFiniteMeasure N := finite_posMass iD.neg
  letI : IsFiniteMeasure p := Measure.isFiniteMeasure_map _ _
  letI : IsFiniteMeasure n := Measure.isFiniteMeasure_map _ _
  have split (h : Space m → ℝ) (bh : BoundedBorel h) :
      ((∫ z, h (T z)*d z ∂γ) = ∫ x, h x*D x ∂τ) ↔
      ((∫ x, h x ∂(p+N)) = ∫ x, h x ∂(n+P)) := by
    rw [integral_add_measure (bh.integrable p) (bh.integrable N),
      integral_add_measure (bh.integrable n) (bh.integrable P)]
    change _ ↔ (∫ x, h x ∂(posMass γ d).map T) + _ = (∫ x, h x ∂(posMass γ (-d)).map T) + _
    rw [integral_map mt.aemeasurable bh.1.aestronglyMeasurable,
      integral_map mt.aemeasurable bh.1.aestronglyMeasurable]
    rw [integral_split (g:=fun z => h (T z)) md id (bounded_comp bh mt),integral_split mD iD bh]
    change _ - _ = _ - _ ↔ _ + _ = _ + _
    constructor <;> intro H <;> linarith
  have smooth (h : Space m → ℝ) (th : TestOn O h) := (split h (test_bounded th)).mp (tested h th)
  have restrictEq : (p+N).restrict O=(n+P).restrict O := by
    ext A ms
    rw [Measure.restrict_apply ms,Measure.restrict_apply ms]
    apply le_antisymm
    · apply ChordHessianKernel.measure_le_of_nonneg_tests _ _ op (fun h th _ => (smooth h th).le) (ms.inter op.measurableSet) inter_subset_right
    · apply ChordHessianKernel.measure_le_of_nonneg_tests _ _ op (fun h th _ => (smooth h th).ge) (ms.inter op.measurableSet) inter_subset_right
  apply (split g bg).mpr
  calc
    _ = ∫ x in O, g x ∂(p+N) := (setIntegral_eq_integral_of_forall_compl_eq_zero off).symm
    _ = ∫ x in O, g x ∂(n+P) := by rw [restrictEq]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero off

end AFEquality.NullExtremeInterior.PencilTransfer
