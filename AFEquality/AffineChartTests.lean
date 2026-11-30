/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.HessianDensity
import AFEquality.HessianCalculus

/-! Affine first slots have zero mixed mass on compact sets of the chart interior. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set MeasureTheory
variable {m : ℕ} (W : MixedChartWindow (m+1)) (i : Fin (m+2)) (B : Fin m → W.Entry)

theorem hessianDensity_zero : W.hessianDensity i B 0 = 0 := by
  have zero (a b : Fin (m+1)) : W.boundedComponent (0 : Space (m+1) → Bilinear (m+1)) a b = 0 := by
    classical
    funext x
    by_cases mem : x ∈ W.region <;> simp [boundedComponent,component,indicator_apply,mem]
  simp only [hessianDensity,weightedCoefficient,zero,VectorMeasure.withDensity_zero,Finset.sum_const_zero]

def affineEntry (L : Space (m+1) →L[ℝ] ℝ) (c : ℝ) : W.Entry := ⟨(fun x => L x+c),by
  refine ⟨W.convex,?_⟩
  intro x _ y _ a b _ _ ab
  simp only [map_add,map_smul,smul_eq_mul]
  nlinarith only [congrArg (fun t : ℝ => t*c) ab]⟩

theorem affine_entry_hessian (L : Space (m+1) →L[ℝ] ℝ) (c : ℝ) : actualHessian (W.affineEntry L c).val = 0 := by
  have e : fderiv ℝ (fun x => L x+c) = (fun _ => L) := funext fun x => (L.hasFDerivAt.add_const c).fderiv
  change fderiv ℝ (fderiv ℝ (fun x => L x+c)) = 0
  rw [e]
  funext x
  exact fderiv_const_apply L

theorem affine_mass_compact (L : Space (m+1) →L[ℝ] ℝ) (c : ℝ)
    {K : Set (Space (m+1))} (hK : IsCompact K) (inc : K ⊆ interior W.region) :
    W.mass i (Fin.cons (W.affineEntry L c) B) K = 0 := by
  let f := W.ofEntry (W.affineEntry L c)
  have cf : ContDiff ℝ 2 f.val := L.contDiff.add contDiff_const
  have e := W.mixedOperator_eq_hessianDensity_on i B f cf hK inc hK.measurableSet Subset.rfl
  change W.mixedOperator i B (W.ofEntry (W.affineEntry L c)) K =
    W.hessianDensity i B (actualHessian (W.affineEntry L c).val) K at e
  rw [W.mixedOperator_convex,W.affine_entry_hessian,W.hessianDensity_zero,_root_.zero_apply,
    Measure.toSignedMeasure_apply_measurable hK.measurableSet] at e
  exact ((ENNReal.toReal_eq_zero_iff _).mp e).resolve_right (measure_ne_top _ _)

end AFEquality.Extrusion.MixedChartWindow
