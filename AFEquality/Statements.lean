/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MixedVolume
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Statements of Theorems 1 and 2 and the Corollary.
The mixed area measure is specified by its defining integral against every support function.
Each assertion involving it requires a finite Borel measure to exist. -/

noncomputable section

namespace AFEquality

open MeasureTheory Set

/-- Integral characterization of the mixed area measure (§1 of the paper). -/
def IsMixedAreaMeasure {m : ℕ} (C : Fin m → Body (m+1)) (μ : Measure (Sphere (m+1))) : Prop :=
  IsFiniteMeasure μ ∧ ∀ K : Body (m+1),
    ∫ u, sphereSupport K u ∂μ = ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons K C)

variable {k : ℕ}

def afVolume (K L : Body (k+2)) (C : Fin k → Body (k+2)) : ℝ :=
  mixedVolume (Fin.cons K (Fin.cons L C))

def DegeneratePair (C : Fin k → Body (k+2)) (M N : Body (k+2)) : Prop :=
  (¬ ∃ v, M = N + pointBody v) ∧ afVolume M N C = 0 ∧
    afVolume M (ballBody _) C = afVolume N (ballBody _) C

def EqualityOn (C : Fin k → Body (k+2)) (K L : Body (k+2)) (s : Set (Sphere (k+2))) : Prop :=
  ∃ (a : ℝ) (_ : 0 < a) (v : Space (k+2)) (m : ℕ) (M N : Fin m → Body (k+2)),
    (∀ i, DegeneratePair C (M i) (N i)) ∧
      EqOn (sphereSupport (K + ∑ i, N i))
        (sphereSupport (a • L + pointBody v + ∑ i, M i)) s

theorem equalityOn_closure (C : Fin k → Body (k+2)) (K L : Body (k+2)) (s : Set (Sphere (k+2))) :
    EqualityOn C K L (closure s) ↔ EqualityOn C K L s := by
  simp only [EqualityOn, sphereSupport_eqOn_closure]

def AFEqualityCase (K L : Body (k+2)) (C : Fin k → Body (k+2)) : Prop :=
  afVolume K L C ^ 2 = afVolume K K C * afVolume L L C

/-- Theorem 1 at positive pairing, in ambient dimension d+3. -/
def SupportedClassification : Prop :=
  ∀ (d : ℕ) (C : Fin (d+1) → Body (d+3)),
    ∃ μ : Measure (Sphere (d+3)), IsMixedAreaMeasure (Fin.cons (ballBody _) C) μ ∧
      ∀ K L : Body (d+3), 0 < afVolume K L C →
        (AFEqualityCase K L C ↔ EqualityOn C K L μ.support)

/-- Support assertion for a single tuple, with existence of the representing measure. -/
def SchneiderFor {m : ℕ} (C : Fin m → Body (m+1)) : Prop :=
  ∃ μ : Measure (Sphere (m+1)), IsMixedAreaMeasure C μ ∧ μ.support = closure (extremeDirections C)

/-- Theorem 2 in dimension four. -/
def SchneiderFour : Prop := ∀ C : Fin 3 → Body 4, SchneiderFor C

/-- Theorem 2 in dimension five, with the ball in one slot. -/
def BallSupportFive : Prop :=
  ∀ C : Fin 3 → Body 5, SchneiderFor (Fin.cons (ballBody 5) C)

/-- The Corollary: the extreme-direction version of Theorem 1 for dimensions 3, 4, and 5. -/
def ExtremeClassificationThroughFive : Prop :=
  ∀ (d : ℕ), d ≤ 2 → ∀ (C : Fin (d+1) → Body (d+3)) (K L : Body (d+3)),
    0 < afVolume K L C →
      (AFEqualityCase K L C ↔ EqualityOn C K L (extremeDirections (Fin.cons (ballBody _) C)))

end AFEquality
