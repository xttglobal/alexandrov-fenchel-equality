/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Approximation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open MeasureTheory
namespace AFEquality

/-- Evaluating one additional difference tests additivity in a single argument.
This identity uses the defining volume polarization, including for flat bodies. -/
theorem volumeDifferences_at_base {m : ℕ} (B A : Body (m+1)) (C : Fin m → Body (m+1)) :
    volumeDifferences (A :: List.ofFn C) B =
      ((m+1).factorial : ℝ) *
        (mixedVolume (Fin.cons (B+A) C) - mixedVolume (Fin.cons B C)) := by
  have hfac : ((m+1).factorial : ℝ) ≠ 0 := by positivity
  simp only [mixedVolume, List.ofFn_cons, volumeDifferences, List.foldr_cons, fwdDiff, zero_add]
  field_simp
  ring

/-- A representing area measure makes the top reference difference independent of
the base body. The measure may be supplied directly by the lower-dimensional
induction step, with no assumptions of full dimension on the projected faces. -/
theorem volumeDifferences_base_of_area {m : ℕ} {C : Fin m → Body (m+1)}
    {μ : Measure (Sphere (m+1))} (hμ : IsMixedAreaMeasure C μ) (B A : Body (m+1)) :
    volumeDifferences (A :: List.ofFn C) B =
      ((m+1).factorial : ℝ) * mixedVolume (Fin.cons A C) := by
  letI := hμ.1
  have hI (K : Body (m+1)) : Integrable (sphereSupport K) μ :=
    (sphereSupport K).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : (∫ u, sphereSupport (B+A) u ∂μ) =
      (∫ u, sphereSupport B u ∂μ) + ∫ u, sphereSupport A u ∂μ := by
    change (∫ u : Sphere (m+1), h (B+A) u.val ∂μ) = _
    simp_rw [h_add]
    exact integral_add (hI B) (hI A)
  simp only [hμ.2] at hsum
  have hd : ((m+1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← mul_add, mul_right_inj' hd] at hsum
  rw [volumeDifferences_at_base, hsum, add_sub_cancel_left]

/-- Polytopal tests for a given reference tuple suffice, even for an arbitrary
base body and a possibly flat distinguished direction. -/
theorem volumeDifferences_base_of_polytope_tests {m : ℕ} (C : Fin m → Body (m+1))
    (μ : FiniteMeasure (Sphere (m+1))) (h : ∀ K : Body (m+1), IsPolytope K →
      (∫ u, sphereSupport K u ∂μ) = ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons K C))
    (B A : Body (m+1)) : volumeDifferences (A :: List.ofFn C) B =
      ((m+1).factorial : ℝ) * mixedVolume (Fin.cons A C) :=
  volumeDifferences_base_of_area (isMixedAreaMeasure_of_polytope_tests μ h) B A

/-- Monotonicity for the free slot follows from the positive representing measure. -/
theorem mixedVolume_mono_of_area {m : ℕ} {C : Fin m → Body (m+1)}
    {μ : Measure (Sphere (m+1))} (hμ : IsMixedAreaMeasure C μ)
    {K L : Body (m+1)} (hKL : (K : Set (Space (m+1))) ⊆ L) :
    mixedVolume (Fin.cons K C) ≤ mixedVolume (Fin.cons L C) := by
  letI := hμ.1
  have hI (B : Body (m+1)) : Integrable (sphereSupport B) μ :=
    (sphereSupport B).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have H := integral_mono (hI K) (hI L) fun u => (support_le K (innerSL ℝ u.val)).mpr
    fun _ hx => le_support L _ (hKL hx)
  rw [hμ.2, hμ.2] at H
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < ((m+1 : ℕ) : ℝ))).mp H

theorem mixedVolume_nonneg_of_area {m : ℕ} {C : Fin m → Body (m+1)}
    {μ : Measure (Sphere (m+1))} (hμ : IsMixedAreaMeasure C μ) (K : Body (m+1)) :
    0 ≤ mixedVolume (Fin.cons K C) := by
  obtain ⟨x, hx⟩ := K.nonempty
  have hs : (pointBody x : Set (Space (m+1))) ⊆ K := Set.singleton_subset_iff.mpr hx
  have h := mixedVolume_mono_of_area hμ hs
  rw [mixedVolume_point (Ks := Fin.cons (pointBody x) C) 0 x (Fin.cons_zero ..)] at h
  exact h

/-- After projecting the reference bodies, the polarized shell integrand is
constant along its pencil. Its integral is the interval length times the
factorial-normalized mixed face volume. -/
theorem integrated_projected_differences {m : ℕ} (A : Body (m+2))
    (C : Fin m → Body (m+2)) (π : Body (m+2) → Body (m+1))
    {μ : Measure (Sphere (m+1))} (hμ : IsMixedAreaMeasure (π ∘ C) μ)
    (B : ℝ → Body (m+1)) (s t : ℝ) :
    (∫ r in s..t, volumeDifferences ((A :: List.ofFn C).map π) (B r)) =
      (t-s) * ((m+1).factorial : ℝ) * mixedVolume (Fin.cons (π A) (π ∘ C)) := by
  simp only [List.map_cons, List.map_ofFn]
  simp_rw [volumeDifferences_base_of_area hμ]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_assoc]

/-- Taking reference differences through a polytope shell formula with a fixed
finite set of normals. The base may range over any family stable under the
chosen increments. The integrability assumption concerns ordinary projected
volumes only. -/
theorem volumeDifferences_shell {m : ℕ} {ι : Type*} [Fintype ι]
    (P : Body (m+1)) (s t : ℝ) (D : Set (Body (m+1))) (w : ι → ℝ)
    (π : ι → Body (m+1) → Body m)
    (hπ : ∀ i K A, π i (K+A) = π i K + π i A)
    (hI : ∀ K ∈ D, ∀ i, IntervalIntegrable (fun r : ℝ => bodyVolume (π i (K+r • P))) volume s t)
    (hV : ∀ K ∈ D, bodyVolume (K+t • P) - bodyVolume (K+s • P) =
      ∑ i, w i * ∫ r in s..t, bodyVolume (π i (K+r • P))) :
    ∀ (L : List (Body (m+1))), (∀ K ∈ D, ∀ A ∈ L, K+A ∈ D) → ∀ K ∈ D,
      (∀ i, IntervalIntegrable
        (fun r : ℝ => volumeDifferences (L.map (π i)) (π i (K+r • P))) volume s t) ∧
      volumeDifferences L (K+t • P) - volumeDifferences L (K+s • P) =
        ∑ i, w i * ∫ r in s..t, volumeDifferences (L.map (π i)) (π i (K+r • P)) := by
  intro L
  induction L with
  | nil => exact fun _ K hK => ⟨hI K hK, hV K hK⟩
  | cons A L ih =>
    intro hD K hK
    have hD' : ∀ B ∈ D, ∀ X ∈ L, B+X ∈ D :=
      fun B hB X hX => hD B hB X (List.mem_cons_of_mem A hX)
    obtain ⟨i₀,v₀⟩ := ih hD' K hK
    obtain ⟨i₁,v₁⟩ := ih hD' (K+A) (hD K hK A (List.mem_cons_self ..))
    have face (i : ι) (r : ℝ) :
        volumeDifferences ((A::L).map (π i)) (π i (K+r • P)) =
        volumeDifferences (L.map (π i)) (π i (K+A+r • P)) -
        volumeDifferences (L.map (π i)) (π i (K+r • P)) := by
      have eq : π i (K+r • P) + π i A = π i (K+A+r • P) := by
        rw [← hπ i (K+r • P) A, add_right_comm K (r • P) A]
      exact congrArg (fun X => volumeDifferences (L.map (π i)) X -
        volumeDifferences (L.map (π i)) (π i (K+r • P))) eq
    simp_rw [face]
    refine ⟨fun i => (i₁ i).sub (i₀ i), ?_⟩
    simp_rw [intervalIntegral.integral_sub (i₁ _) (i₀ _), mul_sub]
    rw [Finset.sum_sub_distrib, ← v₁, ← v₀]
    change (volumeDifferences L (K+t • P+A) - volumeDifferences L (K+t • P)) -
      (volumeDifferences L (K+s • P+A) - volumeDifferences L (K+s • P)) = _
    rw [add_right_comm K (t • P) A, add_right_comm K (s • P) A]
    abel

/-- Permuting slots moves an arbitrary update to the first argument. -/
theorem mixedVolume_update_first {m : ℕ} (D : Fin (m+1) → Body (m+1)) (i : Fin (m+1))
    (P : Body (m+1)) :
    mixedVolume (Function.update D i P) =
      mixedVolume (Fin.cons P (Fin.tail (D ∘ Equiv.swap 0 i))) := by
  classical
  let σ := Equiv.swap 0 i
  have hs : σ 0 = i := Equiv.swap_apply_left 0 i
  rw [← mixedVolume_perm (Function.update D i P) σ]
  congr 1
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [Function.comp_apply, hs]
  · have hn : σ k.succ ≠ i := fun h => Fin.succ_ne_zero k (σ.injective (h.trans hs.symm))
    change Function.update D i P (σ k.succ) = D (σ k.succ)
    exact Function.update_of_ne hn _ _

end AFEquality
