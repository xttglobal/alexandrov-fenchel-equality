/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MixedHessianTrace

/-! Local positivity of the mixed Hessian operator for functions convex only on a smaller domain. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set MeasureTheory
variable {m : ℕ} (W V : MixedChartWindow (m+1)) (i : Fin (m+2))

def restrictEntry (dom : V.domain ⊆ W.domain) (f : W.Entry) : V.Entry :=
  ⟨f.val,f.property.subset dom V.convex⟩

theorem mass_restrict_window (F : Fin (m+1) → W.Entry) (G : Fin (m+1) → V.Entry)
    (region : V.region ⊆ W.region) (agree : ∀ j, EqOn (F j).val (G j).val V.region) :
    (W.mass i F).restrict (interior V.region) = V.mass i G := by
  let C := W.representative i ∘ F
  have rep (j) : EqOn (chartFunction i (C j)) (G j).val V.region :=
    ((W.representative_eq i (F j)).mono region).trans (agree j)
  rw [V.mass_eq_restrict_of_representation i G C rep]
  exact Measure.restrict_restrict_of_subset (interior_mono region)

/-- If a support difference is convex on a smaller chart, the restriction of its signed
mixed measure there is the positive mixed measure of that convex representative. -/
theorem mixedOperator_local_convex (dom : V.domain ⊆ W.domain) (region : V.region ⊆ W.region)
    (B : Fin m → W.Entry) (v : W.dcSpace) (g : V.Entry) (eq : EqOn v.val g.val V.region) :
    (W.mixedOperator i B v).restrict (interior V.region) =
      (V.mass i (Fin.cons g (W.restrictEntry V dom ∘ B))).toSignedMeasure := by
  obtain ⟨P,Q,rep⟩ := v.property
  let p := W.restrictEntry V dom P
  let q := W.restrictEntry V dom Q
  let A := W.restrictEntry V dom ∘ B
  have cv (f : W.Entry) : ((W.mass i (Fin.cons f B)).toSignedMeasure).restrict (interior V.region) =
      (V.mass i (Fin.cons (W.restrictEntry V dom f) A)).toSignedMeasure := by
    rw [VectorMeasure.restrict_toSignedMeasure isOpen_interior.measurableSet]
    apply Measure.toSignedMeasure_congr
    exact W.mass_restrict_window V i _ _ region (fun j => Fin.cases (fun _ _ => rfl) (fun _ _ _ => rfl) j)
  have add : V.mass i (Fin.cons p A) = V.mass i (Fin.cons g A)+V.mass i (Fin.cons q A) := by
    apply V.mass_add i
    intro x hx
    have e := eq hx
    rw [rep] at e
    exact sub_eq_iff_eq_add.mp e
  have signed := Measure.toSignedMeasure_congr add
  rw [Measure.toSignedMeasure_add] at signed
  rw [W.mixedOperator_rep i B v P Q rep,VectorMeasure.restrict_sub,cv,cv]
  exact sub_eq_iff_eq_add.mpr signed

theorem mixedOperator_local_nonneg (dom : V.domain ⊆ W.domain) (region : V.region ⊆ W.region)
    (B : Fin m → W.Entry) (v : W.dcSpace) (conv : ConvexOn ℝ V.domain v.val)
    {D : Set (Space (m+1))} (ms : MeasurableSet D) (sub : D ⊆ interior V.region) :
    0 ≤ W.mixedOperator i B v D := by
  have e := W.mixedOperator_local_convex V i dom region B v ⟨v.val,conv⟩ (fun _ _ => rfl)
  have applyD := congrArg (fun μ : SignedMeasure (Space (m+1)) => μ D) e
  rw [VectorMeasure.restrict_apply _ isOpen_interior.measurableSet ms,inter_eq_left.mpr sub,
    Measure.toSignedMeasure_apply_measurable ms] at applyD
  rw [applyD]; exact ENNReal.toReal_nonneg

end AFEquality.Extrusion.MixedChartWindow
