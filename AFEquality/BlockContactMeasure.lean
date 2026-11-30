/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.IntrinsicBlockRigidity
import AFEquality.BlockDomination
import Mathlib.MeasureTheory.Measure.Sub

/-! The contact argument for replacing a maximal block. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped RealInnerProductSpace NNReal
variable {m : ℕ}

/-- A test that is nonpositive on all full-dimensional diagonal area measures
and has zero mean at a centered spanning measure agrees with a linear function
on that measure's support. -/
theorem linear_on_support_of_contact (μ : Measure (Sphere (m+2))) [IsFiniteMeasure μ]
    (center : centeredSpherical μ) (span : spanningSpherical μ) (f : C(Sphere (m+2),ℝ))
    (zero : (∫ u, f u ∂μ) = 0) (upper : ∀ Q : Body (m+2), (0 : Space (m+2)) ∈ interior (Q : Set _) →
      (∫ u, f u ∂(mixedAreaMeasure (fun _ : Fin (m+1) => Q))) ≤ 0) :
    ∃ x : Space (m+2), ∀ u ∈ μ.support, f u = ⟪u.val,x⟫ := by
  apply linear_on_support_of_dominated_diagonal μ center span f
  intro Q hQ small
  let ν := (mixedAreaMeasure (fun _ : Fin (m+1) => Q)).toMeasure
  let β := ((2:ℝ≥0) • μ-ν)+μ
  have eq : β+ν = (μ+μ)+μ := by
    dsimp only [β]
    rw [add_right_comm,Measure.sub_add_cancel_of_le small,two_smul]
  have integr (g : C(Sphere (m+2),ℝ)) (η : Measure (Sphere (m+2))) [IsFiniteMeasure η] :
      Integrable g η := g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have total (g : C(Sphere (m+2),ℝ)) :
      (∫ u, g u ∂β) + (∫ u, g u ∂ν) = 3*(∫ u, g u ∂μ) := by
    rw [←integral_add_measure (integr g β) (integr g ν),eq,
      integral_add_measure (integr g (μ+μ)) (integr g μ),integral_add_measure (integr g μ) (integr g μ)]
    ring
  have cb : centeredSpherical β := by
    intro x
    let g : C(Sphere (m+2),ℝ) := ⟨fun u => ⟪u.val,x⟫,continuous_subtype_val.inner continuous_const⟩
    have ht := total g
    change (∫ u : Sphere (m+2), ⟪u.val,x⟫ ∂β)+(∫ u : Sphere (m+2), ⟪u.val,x⟫ ∂ν) =
      3*(∫ u : Sphere (m+2), ⟪u.val,x⟫ ∂μ) at ht
    simpa only [mixedArea_centered (fun _ : Fin (m+1) => Q) x,center x,mul_zero,add_zero,ν] using ht
  have sb : spanningSpherical β := by
    have le : μ ≤ β := Measure.le_add_left le_rfl
    apply top_unique
    rw [←span]
    exact Submodule.span_mono (image_mono (Measure.support_mono le))
  obtain ⟨T,hi,realized⟩ := minkowski_existence β cb sb
  have uβ := upper T hi
  change (∫ u, f u ∂(mixedAreaMeasure (fun _ : Fin (m+1) => T) : Measure _)) ≤ 0 at uβ
  rw [realized] at uβ
  have uν : (∫ u, f u ∂ν) ≤ 0 := upper Q hQ
  have ht := total f
  rw [zero,mul_zero] at ht
  change (∫ u, f u ∂ν) = 0
  linarith only [uν,uβ,ht]

/-- Contact passes to every centered finite measure with support contained in
the original support, including singular replacement area measures. -/
theorem integral_zero_of_contact_support (μ ν : Measure (Sphere (m+2))) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (center : centeredSpherical μ) (span : spanningSpherical μ)
    (cν : centeredSpherical ν) (sub : ν.support ⊆ μ.support) (f : C(Sphere (m+2),ℝ))
    (zero : (∫ u, f u ∂μ) = 0) (upper : ∀ Q : Body (m+2), (0 : Space (m+2)) ∈ interior (Q : Set _) →
      (∫ u, f u ∂(mixedAreaMeasure (fun _ : Fin (m+1) => Q))) ≤ 0) : (∫ u, f u ∂ν) = 0 := by
  obtain ⟨x,hx⟩ := linear_on_support_of_contact μ center span f zero upper
  refine (integral_congr_ae ?_).trans (cν x)
  filter_upwards [Measure.support_mem_ae (μ:=ν)] with u hu
  exact hx u (sub hu)

end AFEquality.SubspaceProduct
