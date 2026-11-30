/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.OrdinaryInequality
import AFEquality.Sufficiency

/-! The sufficient direction of Theorem 1 for arbitrary compact convex bodies. -/

noncomputable section
namespace AFEquality
open MeasureTheory

/-- A supported decomposition implies equality with respect to the canonical
mixed area measure of the given reference bodies. -/
theorem supported_decomposition_implies_equality {k : ℕ} (C : Fin k → Body (k+2))
    {K L : Body (k+2)}
    (dec : EqualityOn C K L (mixedAreaMeasure (Fin.cons (ballBody _) C) : Measure _).support) :
    AFEqualityCase K L C :=
  equality_of_supported_decomposition
    (fun P => (mixedAreaMeasure (Fin.cons P C) : Measure _))
    (fun P => mixedAreaMeasure_represents (Fin.cons P C))
    (fun P Q => alexandrov_fenchel k P Q C) dec

end AFEquality
