/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolarPairAnnihilationPhysicalBox
import AFEquality.ConjugateHessianDisintegrationTheorem

/-! The transverse stress identity for the original partner on a chord patch in
the original coordinates. -/

noncomputable section
namespace AFEquality.Extrusion.PolarPair
open Set MeasureTheory WallEdge MixedChartWindow NullExtremeInterior ConjugateHessianDisintegration
open scoped NNReal

theorem physical_transverse_pair (W : MixedChartWindow 3) (i : Fin 4) (f g : W.Entry)
    {P : ChordPatch W.domain f.val} (S : Source P) (H : Tensor 3) (hh : IsHessianOn H f.val P.O)
    (sub : S.N ⊆ interior W.region) :
    let β' := S.β.comap (Subtype.val : S.Y → Space 2)
    β' ≠ 0 ∧ ∃ k : S.Y → Measure ℝ, Measurable k ∧ (∃ K : ℝ≥0, ∀ y, k y univ ≤ K) ∧
      (∀ y, IsFiniteMeasure (k y) ∧ IsBendOn (fun s => g.val (chartPoint P.w y s)) S.I (k y)) ∧
      ∀ ζ, TestOn S.N ζ → ∀ a c : Fin 2,
        stressTest W i (Fin.cons g (fun _ => f)) (transverseTest ζ (fun x j => P.slope x j) a c) =
          ∫ y : S.Y, ∫ s, ζ (chartPoint P.w y s) * (S.E₀ y a c+s*S.E₁ y a c)/6 ∂(k y) ∂β' :=
  physical_transverse_pair_of_represents W i f g S H hh sub (S.represents W.isOpen f.property H hh)

end AFEquality.Extrusion.PolarPair
