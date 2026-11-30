/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.HessianTraceIntegrals
import AFEquality.LocalMongeAmpereIBP

/-! A bounded Borel representative of the canonical mixed operator in the common trace measure. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory

variable {X : Type*} [MeasurableSpace X]

theorem BoundedBorel.compact_indicator {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [T2Space X]
    {K : Set X} (hc : IsCompact K) {f : X → ℝ} (h : Continuous f) : BoundedBorel (K.indicator f) := by
  obtain ⟨c,b⟩ := hc.exists_bound_of_continuousOn h.continuousOn
  refine ⟨h.measurable.indicator hc.measurableSet,max 0 c,fun x => ?_⟩
  by_cases mem : x ∈ K
  · rw [indicator_of_mem mem]; exact (b x mem).trans (le_max_right _ _)
  · rw [indicator_of_notMem mem,norm_zero]; exact le_max_left _ _

theorem BoundedBorel.indicator {f : X → ℝ} (h : BoundedBorel f) {D : Set X} (ms : MeasurableSet D) : BoundedBorel (D.indicator f) := by
  refine ⟨h.1.indicator ms,max 0 h.2.choose,fun x => ?_⟩
  by_cases mem : x ∈ D
  · rw [indicator_of_mem mem]; exact (h.2.choose_spec x).trans (le_max_right _ _)
  · rw [indicator_of_notMem mem,norm_zero]; exact le_max_left _ _

theorem BoundedBorel.sum {ι : Type*} (s : Finset ι) (f : ι → X → ℝ) (hb : ∀ j ∈ s, BoundedBorel (f j)) :
    BoundedBorel (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp,0,by simp⟩
  | insert a J ha ih =>
    have aB := hb a (Finset.mem_insert_self _ _)
    have jB := ih (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert ha]
    exact ⟨aB.1.add jB.1,aB.2.choose+jB.2.choose,fun x => (norm_add_le ..).trans (add_le_add (aB.2.choose_spec x) (jB.2.choose_spec x))⟩

namespace Extrusion.MixedChartWindow
variable {m : ℕ} (W : MixedChartWindow (m+1)) (i : Fin (m+2)) (B : Fin m → W.Entry)

def clippedDensity (a b : Fin (m+1)) (x : Space (m+1)) :=
  max (-1:ℝ) (min (W.hessianCoefficientDensity i B a b x) 1)

theorem clippedDensity_bounded (a b : Fin (m+1)) : BoundedBorel (W.clippedDensity i B a b) := by
  refine ⟨measurable_const.max ((SignedMeasure.measurable_rnDeriv _ _).min measurable_const),1,fun x => ?_⟩
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem clippedDensity_eq (a b : Fin (m+1)) :
    W.clippedDensity i B a b =ᵐ[W.traceMass i B] W.hessianCoefficientDensity i B a b := by
  filter_upwards [W.coefficient_density_abs_le_one i B a b] with x hx
  exact (congrArg (max (-1:ℝ)) (min_eq_left (abs_le.mp hx).2)).trans (max_eq_right (abs_le.mp hx).1)

def traceOperator (A : Space (m+1) → Bilinear (m+1)) (x : Space (m+1)) :=
  ∑ a, ∑ b, W.boundedComponent A a b x * W.clippedDensity i B a b x

theorem traceOperator_bounded {A : Space (m+1) → Bilinear (m+1)} (h : Continuous A) :
    BoundedBorel (W.traceOperator i B A) :=
  BoundedBorel.sum _ _ fun a _ => BoundedBorel.sum _ _ fun b _ =>
    (BoundedBorel.compact_indicator W.compact (component_continuous h a b)).mul (W.clippedDensity_bounded i B a b)

theorem hessianDensity_traceOperator {A : Space (m+1) → Bilinear (m+1)} (h : Continuous A) :
    W.hessianDensity i B A = (W.traceMass i B).withDensityᵥ (W.traceOperator i B A) := by
  ext D ms
  have individual (a b : Fin (m+1)) :
      W.weightedCoefficient i B A a b D = ∫ x in D, W.boundedComponent A a b x*W.clippedDensity i B a b x ∂W.traceMass i B := by
    let g := W.boundedComponent A a b
    have bound : BoundedBorel g := BoundedBorel.compact_indicator W.compact (component_continuous h a b)
    rw [weightedCoefficient,VectorMeasure.withDensity_apply (W.component_integrable i B h a b),← VectorMeasure.integral_indicator ms]
    rw [W.coefficient_integral_trace i B a b _ (bound.indicator ms),← integral_indicator ms]
    apply integral_congr_ae
    filter_upwards [W.clippedDensity_eq i B a b] with x eq
    by_cases mem : x ∈ D <;> simp [indicator_apply,mem,eq,g]
  simp only [hessianDensity,_root_.sum_apply,individual,withDensityᵥ_apply ((W.traceOperator_bounded i B h).integrable _) ms]
  let e := fun (a b : Fin (m+1)) x => W.boundedComponent A a b x*W.clippedDensity i B a b x
  have ints (a b : Fin (m+1)) : IntegrableOn (e a b) D (W.traceMass i B) := by
    exact (((BoundedBorel.compact_indicator W.compact (component_continuous h a b)).mul (W.clippedDensity_bounded i B a b)).integrable _).integrableOn
  have row (a) : IntegrableOn (fun x => ∑ b, e a b x) D (W.traceMass i B) := integrable_finsetSum _ (fun b _ => ints a b)
  change (∑ a, ∑ b, ∫ x in D, e a b x ∂W.traceMass i B) = ∫ x in D, ∑ a, ∑ b, e a b x ∂W.traceMass i B
  rw [integral_finsetSum _ (fun a _ => row a)]
  apply Finset.sum_congr rfl
  intro a _
  exact (integral_finsetSum _ (fun b _ => ints a b)).symm

theorem smooth_mixed_mass_density (g : W.Entry) (smooth : ContDiff ℝ 2 g.val) {K : Set (Space (m+1))}
    (hc : IsCompact K) (inc : K ⊆ interior W.region) {D : Set (Space (m+1))} (ms : MeasurableSet D) (sub : D ⊆ K) :
    (W.mass i (Fin.cons g B)).real D = ∫ x in D, W.traceOperator i B (actualHessian g.val) x ∂W.traceMass i B := by
  have e := W.mixedOperator_eq_hessianDensity_on i B (W.ofEntry g) smooth hc inc ms sub
  have ct := actualHessian_continuous smooth
  change W.mixedOperator i B (W.ofEntry g) D = W.hessianDensity i B (actualHessian g.val) D at e
  rw [W.mixedOperator_convex,Measure.toSignedMeasure_apply_measurable ms,W.hessianDensity_traceOperator i B ct,
    withDensityᵥ_apply ((W.traceOperator_bounded i B ct).integrable _) ms] at e
  exact e

end Extrusion.MixedChartWindow
end AFEquality
