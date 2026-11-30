/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MeasureUniqueness
import Mathlib.MeasureTheory.Measure.Support

/-! Finite atomic measures, their integrals, and the support of polytopal face weights. -/

noncomputable section
namespace AFEquality

open Set MeasureTheory
open scoped Topology NNReal
variable {n : ℕ}

def weightedAtoms (S : Finset (Sphere n)) (w : Sphere n → ℝ) : Measure (Sphere n) :=
  ∑ u ∈ S, (w u).toNNReal • Measure.dirac u

instance (S : Finset (Sphere n)) (w : Sphere n → ℝ) : IsFiniteMeasure (weightedAtoms S w) := by
  unfold weightedAtoms
  infer_instance

theorem weightedAtoms_integral (S : Finset (Sphere n)) (w : Sphere n → ℝ) (hw : ∀ u ∈ S, 0 ≤ w u)
    (f : C(Sphere n,ℝ)) : ∫ x, f x ∂(weightedAtoms S w) = ∑ u ∈ S, f u * w u := by
  rw [weightedAtoms,integral_finsetSum_measure (fun u _ => (integrable_dirac (by simp)).smul_measure_nnreal)]
  apply Finset.sum_congr rfl
  intro u hu
  rw [integral_smul_nnreal_measure,integral_dirac]
  change (Real.toNNReal (w u) : ℝ) * f u = _
  rw [Real.coe_toNNReal _ (hw u hu),mul_comm]

private theorem support_atom (r : ℝ≥0) (u : Sphere n) {x : Sphere n} :
    x ∈ (r • Measure.dirac u).support ↔ x = u ∧ 0 < r := by
  by_cases hr : r = 0
  · simp [hr]
  have pos : 0 < r := pos_iff_ne_zero.mpr hr
  constructor
  · intro hx
    refine ⟨?_,pos⟩
    by_contra h
    have m := (Measure.mem_support_iff_forall _).mp hx ({u}ᶜ)
      (isClosed_singleton.isOpen_compl.mem_nhds (by simpa using h))
    simpa [Measure.smul_apply,Measure.dirac_apply] using m
  · rintro ⟨rfl,_⟩
    rw [Measure.mem_support_iff_forall]
    intro U hU
    rw [Measure.smul_apply,Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
    simpa using pos

theorem mem_support_weightedAtoms (S : Finset (Sphere n)) (w : Sphere n → ℝ) (u : Sphere n) :
    u ∈ (weightedAtoms S w).support ↔ u ∈ S ∧ 0 < w u := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [weightedAtoms]
  | insert a S ha ih =>
    rw [weightedAtoms,Finset.sum_insert ha,Measure.support_add,mem_union,support_atom]
    change (u = a ∧ 0 < (w a).toNNReal) ∨ u ∈ (weightedAtoms S w).support ↔ _
    rw [ih,Real.toNNReal_pos,Finset.mem_insert]
    grind

end AFEquality
