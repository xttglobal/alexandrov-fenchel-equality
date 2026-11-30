/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MixedHessianTrace
import AFEquality.Subgradients
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! Weak column divergence and compact subgradient cuts for the canonical mixed Hessian. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set MeasureTheory

/-- Distributional divergence of each column, tested with compactly supported scalar fields. -/
def ColumnDivergenceFree {n : ℕ} (D : Set (Space n))
    (S : Space n → Space n → SignedMeasure (Space n)) : Prop :=
  ∀ V : Space n → ℝ, ContDiff ℝ 1 V → HasCompactSupport V → tsupport V ⊆ D →
    ∀ b : Fin n, ∑ a : Fin n, (∫ᵛ x, fderiv ℝ V x (EuclideanSpace.single a 1)
      ∂•(S (EuclideanSpace.single a 1) (EuclideanSpace.single b 1))) = 0

/-- Points whose subgradient meets a specified compact set of slopes. -/
def slopeHit {n : ℕ} (Ω : Set (Space n)) (φ : Space n → ℝ) (K : Set (Space n →L[ℝ] ℝ)) :=
  {x ∈ Ω | (subgradOn Ω φ x ∩ K).Nonempty}

def cutTensor {n : ℕ} (S : Space n → Space n → SignedMeasure (Space n)) (E : Set (Space n))
    (u v : Space n) := (S u v).restrict E

end AFEquality.Extrusion.MixedChartWindow
