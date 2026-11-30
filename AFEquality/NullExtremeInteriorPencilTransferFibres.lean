/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NullExtremeInteriorPencilTransfer
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Disintegrate a rank-one stress over the finite label measure and the
restricted, uniformly finite bending kernel. -/

noncomputable section
namespace AFEquality.NullExtremeInterior.PencilTransfer
open Set MeasureTheory Matrix ProbabilityTheory Extrusion WallEdge
open scoped ENNReal NNReal MeasureTheory

private theorem ae_comp_fst {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {β : Measure Y}
    (κ : Kernel Y Z) {p : Y → Prop} (h : ∀ᵐ y ∂β, p y) : ∀ᵐ z ∂β ⊗ₘ κ, p z.1 := by
  let B := toMeasurable β {y | ¬p y}
  have null : β B=0 := (measure_toMeasurable _).trans (ae_iff.mp h)
  have good : ∀ᵐ y ∂β, y∉B := measure_eq_zero_iff_ae_notMem.mp null
  have fine := Measure.ae_compProd_of_ae_fst κ (measurableSet_toMeasurable β _).compl good
  exact fine.mono fun z hz => by by_contra bad; exact hz (subset_toMeasurable β _ bad)

private theorem integrable_comp_fst {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {β : Measure Y}
    [IsFiniteMeasure β] (κ : Kernel Y Z) [IsFiniteKernel κ] (f : Y → ℝ) (mf : Measurable f) (hf : Integrable f β) :
    Integrable (fun z : Y × Z => f z.1) (β ⊗ₘ κ) := by
  apply (Measure.integrable_compProd_iff (mf.comp measurable_fst).aestronglyMeasurable).mpr
  refine ⟨ae_of_all β (fun y => ?_),?_⟩
  · change Integrable (fun _ : Z => f y) (κ y)
    exact integrable_const (f y)
  · change Integrable (fun y => ∫ _ : Z, ‖f y‖ ∂κ y) β
    simp only [integral_const,smul_eq_mul]
    apply hf.norm.bdd_mul ((κ.measurable_coe MeasurableSet.univ).ennreal_toReal.aestronglyMeasurable)
    apply ae_of_all
    intro y
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono κ.bound_lt_top.ne (κ.measure_le_bound y univ)

/-- A uniformly finite measure kernel transfers the bounded-chart stress identity into the positive pointwise fibre representation. -/
theorem fibre_outer_of_tests {Y : Type*} [MeasurableSpace Y] (β : Measure Y) [IsFiniteMeasure β]
    {O : Set (Space 3)} (op : IsOpen O) (a : ℝ) (T : Y × ℝ → Space 3) (mt : Measurable T)
    (box : ∀ y s, T (y,s)∈O ↔ s∈Ioo (-a) a)
    (A B : Y → Matrix2) (m0 : ∀ i j, Measurable (fun y => A y i j))
    (m1 : ∀ i j, Measurable (fun y => B y i j)) (i0 : ∀ i j, Integrable (fun y => A y i j) β)
    (i1 : ∀ i j, Integrable (fun y => B y i j) β)
    (ps : ∀ᵐ y ∂β, ∀ s∈Ioo (-a) a, (A y+s • B y).PosSemidef ∧ 0<(A y+s • B y).trace)
    (τ : Measure (Space 3)) (v : Space 3 → Space 2) (bv : ∀ i, BoundedBorel (fun x => v x i))
    (R : Space 3 → ℝ) (ir : Integrable R τ) (k : Y → Measure ℝ) (mk : Measurable k)
    (bound : ∃ K : ℝ≥0, ∀ y, k y univ ≤ K)
    (tested : ∀ ζ, TestOn O ζ → ∀ i j : Fin 2,
      (∫ y, ∫ s, ζ (T (y,s))*(A y i j+s*B y i j)/6 ∂(k y) ∂β) =
      ∫ x, ζ x*(R x*v x i*v x j) ∂τ) :
    ∀ᵐ y ∂β, ∀ᵐ s ∂(k y).restrict (Ioo (-a) a), ∃ r>0, ∀ i j,
      A y i j+s*B y i j=r*v (T (y,s)) i*v (T (y,s)) j := by
  let I := Ioo (-a) a
  let raw : Kernel Y ℝ := ⟨k,mk⟩
  letI : IsFiniteKernel raw := by
    obtain ⟨K,hK⟩ := bound
    exact ⟨K,ENNReal.coe_lt_top,hK⟩
  have mI : MeasurableSet I := isOpen_Ioo.measurableSet
  let κ := raw.restrict mI
  let γ := β ⊗ₘ κ
  let E (z : Y × ℝ) := A z.1+z.2 • B z.1
  have mkappa (y : Y) : κ y = (k y).restrict I := Kernel.restrict_apply raw mI y
  have heights : ∀ᵐ z ∂γ, z.2∈I := by
    apply Measure.ae_compProd_of_ae_ae (measurable_snd mI)
    apply ae_of_all; intro y; rw [mkappa]; exact ae_restrict_mem mI
  have lands : ∀ᵐ z ∂γ, T z∈O := heights.mono fun z hz => (box _ _).mpr hz
  have me (i j : Fin 2) : Measurable (fun z => E z i j) :=
    ((m0 i j).comp measurable_fst).add (measurable_snd.mul ((m1 i j).comp measurable_fst))
  have ie (i j : Fin 2) : Integrable (fun z => E z i j) γ := by
    have h0 := integrable_comp_fst (β:=β) κ _ (m0 i j) (i0 i j)
    have h1 := integrable_comp_fst (β:=β) κ _ (m1 i j) (i1 i j)
    have height_bound : ∀ᵐ z ∂γ, ‖z.2‖ ≤ a :=
      heights.mono fun z hz => abs_le.mpr ⟨hz.1.le,hz.2.le⟩
    exact h0.fun_add (h1.bdd_mul measurable_snd.aestronglyMeasurable height_bound)
  have positive : ∀ᵐ z ∂γ, (E z).PosSemidef ∧ 0<(E z).trace := by
    have ps := ae_comp_fst κ ps
    filter_upwards [ps,heights] with z hz ht using hz z.2 ht
  let R' := ir.aestronglyMeasurable.mk R
  have Rm : Measurable R' := ir.aestronglyMeasurable.measurable_mk
  have Ri : Integrable R' τ := ir.congr ir.aestronglyMeasurable.ae_eq_mk
  have std (ζ : Space 3 → ℝ) (ts : TestOn O ζ) (i j : Fin 2) :
      (∫ z, ζ (T z)*E z i j ∂γ) = ∫ x, ζ x*((6*R' x)*v x i*v x j) ∂τ := by
    have bζ := test_bounded ts
    have it := (ie i j).bdd_mul (bζ.1.comp mt).aestronglyMeasurable (ae_of_all γ fun z => bζ.2.choose_spec (T z))
    have dis := Measure.integral_compProd it
    have restricted (y : Y) : (∫ s, ζ (T (y,s))*E (y,s) i j ∂κ y) =
        6*(∫ s, ζ (T (y,s))*(A y i j+s*B y i j)/6 ∂k y) := by
      rw [mkappa,setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs => ?_),←integral_const_mul]
      · apply integral_congr_ae
        filter_upwards with s
        simp only [E,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
        ring
      · have out : T (y,s)∉tsupport ζ := fun h => hs ((box y s).mp (ts.2.2 h))
        simp [image_eq_zero_of_notMem_tsupport out]
    calc
      _ = ∫ y, ∫ s, ζ (T (y,s))*E (y,s) i j ∂κ y ∂β := dis
      _ = 6*(∫ y : Y, ∫ s, ζ (T (y,s))*(A y i j+s*B y i j)/6 ∂k y ∂β) := by
        simp_rw [restricted]; rw [integral_const_mul]
      _ = 6*(∫ x, ζ x*(R x*v x i*v x j) ∂τ) := congrArg (fun u : ℝ => 6*u) (tested ζ ts i j)
      _ = _ := by
        rw [←integral_const_mul]
        apply integral_congr_ae
        filter_upwards [ir.aestronglyMeasurable.ae_eq_mk] with x hx
        change R x=R' x at hx
        rw [hx]; ring
  have result := outer_of_tests op γ τ T mt lands E me ie positive _ bv (fun x => 6*R' x)
    (measurable_const.mul Rm) (Ri.const_mul 6) std
  have fibres := Measure.ae_ae_of_ae_compProd result
  filter_upwards [fibres] with y hy
  rw [mkappa] at hy
  exact hy

end AFEquality.NullExtremeInterior.PencilTransfer
