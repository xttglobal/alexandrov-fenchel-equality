/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.EuclideanChartMass

/-! First-slot positive linearity in Euclidean mixed Monge–Ampère coordinates. -/

noncomputable section
namespace AFEquality.Extrusion
open Set MeasureTheory Function
open scoped NNReal ENNReal Pointwise
variable {m : ℕ}

theorem bodyChartMeasure_smul_add (i : Fin (m+2)) (C : Fin m → Body (m+2)) (t : ℝ≥0) (P Q : Body (m+2)) :
    bodyChartMeasure i (Fin.cons (t • P+Q) C) = (t : ℝ≥0∞) • bodyChartMeasure i (Fin.cons P C) + bodyChartMeasure i (Fin.cons Q C) := by
  let μ := fun A : Fin (m+1) → Body (m+2) => (mixedAreaMeasure A).toMeasure
  have h := mixedArea_update_summand μ mixedAreaMeasure_represents (Fin.cons P C) 0 t Q
  simp only [Fin.cons_zero,Fin.update_cons_zero] at h
  let weight := fun u : Sphere (m+2) => (chartWeight i u : ℝ≥0∞)
  change ((μ _).withDensity weight).comap _ = (t : ℝ≥0∞) • ((μ _).withDensity weight).comap _ + ((μ _).withDensity weight).comap _
  rw [h,withDensity_add_measure]
  change Measure.comap _ (((((t:ℝ≥0∞) • μ _).withDensity weight) + (μ _).withDensity weight)) = _
  rw [withDensity_smul_measure,(measurableEmbedding_gnomonic i).comap_add,Measure.comap_smul]

namespace MixedChartWindow
variable (W : MixedChartWindow (m+1)) (i : Fin (m+2))

theorem mass_smul_add (t : ℝ≥0) (f g h : W.Entry) (B : Fin m → W.Entry)
    (eq : ∀ x ∈ W.region, h.val x = t*f.val x+g.val x) :
    W.mass i (Fin.cons h B) = (t : ℝ≥0∞) • W.mass i (Fin.cons f B) + W.mass i (Fin.cons g B) := by
  let P := W.representative i f
  let Q := W.representative i g
  let C := W.representative i ∘ B
  have rep (b : W.Entry) (K : Body (m+2)) (hk : EqOn (chartFunction i K) b.val W.region) :
      W.mass i (Fin.cons b B) = (bodyChartMeasure i (Fin.cons K C)).restrict (interior W.region) := by
    apply W.mass_eq_restrict_of_representation
    intro j
    exact Fin.cases hk (fun z => W.representative_eq i (B z)) j
  have rh : EqOn (chartFunction i (t • P+Q)) h.val W.region := by
    intro x hx
    change AFEquality.h ((t:ℝ) • P+Q) (chartVector i x) = _
    rw [eq x hx,h_add,h_smul t.coe_nonneg]
    exact congrArg₂ (fun a b : ℝ => (t:ℝ)*a+b) (W.representative_eq i f hx) (W.representative_eq i g hx)
  rw [rep h _ rh,rep f P (W.representative_eq i f),rep g Q (W.representative_eq i g),bodyChartMeasure_smul_add,
    Measure.restrict_add,Measure.restrict_smul]

theorem mass_add (f g h : W.Entry) (B : Fin m → W.Entry) (eq : ∀ x ∈ W.region, h.val x=f.val x+g.val x) :
    W.mass i (Fin.cons h B) = W.mass i (Fin.cons f B)+W.mass i (Fin.cons g B) := by
  simpa using W.mass_smul_add i 1 f g h B (by simpa using eq)

end MixedChartWindow
end AFEquality.Extrusion
