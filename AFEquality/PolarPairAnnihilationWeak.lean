/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.LocalChartMassContinuity
import AFEquality.HessianDensityWeights
import AFEquality.ScalarDensityIntegral

/-! Weak continuity of the full signed pair stress against continuous
matrix tests in the interior of a convex chart. -/

noncomputable section
namespace AFEquality.Extrusion.PolarPair
open Set Filter MeasureTheory MixedChartWindow
open scoped Topology

variable {m : ℕ} (W : MixedChartWindow (m+1)) (i : Fin (m+2))

theorem stress_test_tendsto
    (B : ℕ → Fin m → W.Entry) (b : Fin m → W.Entry)
    (lim : ∀ j, TendstoLocallyUniformlyOn (fun n => (B n j).val) (b j).val atTop W.domain)
    (u v : Space (m+1)) (ζ : Space (m+1) → ℝ) (ct : Continuous ζ)
    (inside : tsupport ζ ⊆ interior W.region) :
    Tendsto (fun n => ∫ᵛ x, ζ x ∂•(W.mixedHessianTensor i (B n) u v)) atTop
      (𝓝 (∫ᵛ x, ζ x ∂•(W.mixedHessianTensor i b u v))) := by
  have cs : HasCompactSupport ζ := W.compact.of_isClosed_subset (isClosed_tsupport _)
    (inside.trans interior_subset)
  have integ (s : SignedMeasure (Space (m+1))) : s.Integrable ζ := by
    letI := signed_variation_finite s
    exact ct.integrable_of_hasCompactSupport cs
  let q := W.quadraticPairMap u v
  obtain ⟨p,r,eq⟩ := q.property
  have split (F : Fin m → W.Entry) :
      (∫ᵛ x, ζ x ∂•(W.mixedHessianTensor i F u v)) =
        (∫ x, ζ x ∂W.mass i (Fin.cons p F)) - (∫ x, ζ x ∂W.mass i (Fin.cons r F)) := by
    change (∫ᵛ x, ζ x ∂•(W.mixedOperator i F q)) = _
    rw [W.mixedOperator_rep i F q p r eq,
      VectorMeasure.integral_sub_vectorMeasure (integ _) (integ _),
      scalar_signed_integral,scalar_signed_integral]
  have tend (h : W.Entry) :
      Tendsto (fun n => ∫ x, ζ x ∂W.mass i (Fin.cons h (B n))) atTop
        (𝓝 (∫ x, ζ x ∂W.mass i (Fin.cons h b))) := by
    refine W.tendsto_mass_integral_of_locallyUniform i _ _ (fun k => ?_) ζ ct inside
    refine Fin.cases ?_ (fun j => lim j) k
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε pos
    exact Eventually.of_forall fun n x _ => by simpa using pos
  simp_rw [split]
  exact (tend p).sub (tend r)

/-- Pairing a matrix field with every coefficient of the canonical stress. -/
def stressTest (B : Fin m → W.Entry) (Φ : Fin (m+1) → Fin (m+1) → Space (m+1) → ℝ) :=
  ∑ a, ∑ b, ∫ᵛ x, Φ a b x ∂•(W.coefficient i B a b)

theorem stress_matrix_tendsto (B : ℕ → Fin m → W.Entry) (b : Fin m → W.Entry)
    (lim : ∀ j, TendstoLocallyUniformlyOn (fun n => (B n j).val) (b j).val atTop W.domain)
    (Φ : Fin (m+1) → Fin (m+1) → Space (m+1) → ℝ)
    (ct : ∀ a b, Continuous (Φ a b)) (inside : ∀ a b, tsupport (Φ a b) ⊆ interior W.region) :
    Tendsto (fun n => stressTest W i (B n) Φ) atTop (𝓝 (stressTest W i b Φ)) := by
  unfold stressTest
  exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun c _ =>
    stress_test_tendsto W i B b lim _ _ _ (ct a c) (inside a c)

end AFEquality.Extrusion.PolarPair
