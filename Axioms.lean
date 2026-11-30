/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality

/-! Explicit statements of the main results, followed by the axiom report.
Run with `lake env lean Axioms.lean` after `lake build`. -/

open AFEquality MeasureTheory Set

-- The mixed volume is the polarization of Euclidean volume.
example {n : ℕ} (K : Fin n → Body n) :
    mixedVolume K = volumeDifferences (List.ofFn K) 0 / n.factorial := rfl

-- The mixed area measure represents the mixed volume with one free slot.
example {m : ℕ} (C : Fin m → Body (m+1)) (K : Body (m+1)) :
    (∫ u, sphereSupport K u ∂(mixedAreaMeasure C).toMeasure) =
      ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons K C) :=
  (mixedAreaMeasure_represents C).2 K

-- The Alexandrov–Fenchel inequality; all slots may contain any nonempty compact convex sets.
example (k : ℕ) (C : Fin k → Body (k+2)) (K L : Body (k+2)) :
    afVolume K K C * afVolume L L C ≤ afVolume K L C ^ 2 :=
  alexandrov_fenchel k K L C

-- Theorem 1.
example (k : ℕ) (C : Fin k → Body (k+2)) (K L : Body (k+2)) :
    (afVolume K L C ^ 2 = afVolume K K C * afVolume L L C) ↔
      afVolume K L C = 0 ∨
        ∃ (a : ℝ) (_ : 0 < a) (v : Space (k+2)) (m : ℕ) (M N : Fin m → Body (k+2)),
          (∀ i, DegeneratePair C (M i) (N i)) ∧
          EqOn (sphereSupport (K + ∑ i, N i))
            (sphereSupport (a • L + pointBody v + ∑ i, M i))
            (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support :=
  alexandrov_fenchel_equality_iff C K L

-- Theorem 2, dimension four.
example (C : Fin 3 → Body 4) :
    (mixedAreaMeasure C : Measure (Sphere 4)).support = closure (extremeDirections C) :=
  mixed_area_support_four C

-- Theorem 2, dimension five with a ball.
example (C : Fin 3 → Body 5) :
    (mixedAreaMeasure (Fin.cons (ballBody _) C) : Measure (Sphere 5)).support =
      closure (extremeDirections (Fin.cons (ballBody _) C)) :=
  mixed_area_support_five_with_ball C

-- Corollary, dimensions three to five.
example (d : ℕ) (small : d ≤ 2) (C : Fin (d+1) → Body (d+3)) (K L : Body (d+3))
    (pos : 0 < afVolume K L C) :
    (afVolume K L C ^ 2 = afVolume K K C * afVolume L L C) ↔
      EqualityOn C K L (extremeDirections (Fin.cons (ballBody _) C)) :=
  geometric_classification_through_five d small C K L pos

#print axioms AFEquality.alexandrov_fenchel
#print axioms AFEquality.mixedAreaMeasure_represents
#print axioms AFEquality.supported_classification
#print axioms AFEquality.alexandrov_fenchel_equality_iff
#print axioms AFEquality.local_mass_lower_three
#print axioms AFEquality.schneider_four
#print axioms AFEquality.mixed_area_support_four
#print axioms AFEquality.ball_support_five
#print axioms AFEquality.mixed_area_support_five_with_ball
#print axioms AFEquality.geometric_classification_through_five
