/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MeasureUniqueness
import AFEquality.Translations

/-! Derivation of the proportional-measure criterion from the mixed area
integral and the ordinary Alexandrov–Fenchel inequality on convex
bodies. -/

noncomputable section

namespace AFEquality

open MeasureTheory Filter
open scoped Topology NNReal

variable {k : ℕ} {C : Fin k → Body (k+2)}

private theorem test_integrable (T : Body (k+2)) (μ : Measure (Sphere (k+2))) [IsFiniteMeasure μ] :
    Integrable (sphereSupport T) μ :=
  (sphereSupport T).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem afVolume_perturb {L : Body (k+2)} {μ : Measure (Sphere (k+2))}
    (hμ : IsMixedAreaMeasure (Fin.cons L C) μ) (K T : Body (k+2)) {t : ℝ} (ht : 0 ≤ t) :
    afVolume (K+t • T) L C = afVolume K L C + t * afVolume T L C := by
  letI := hμ.1
  have hf (u : Sphere (k+2)) : sphereSupport (K+t • T) u =
      sphereSupport K u + t * sphereSupport T u := by
    change h (K+t • T) _ = _
    rw [h_add, h_smul ht]
    rfl
  have hh := hμ.2 (K+t • T)
  simp_rw [hf] at hh
  rw [integral_add (test_integrable K μ) ((test_integrable T μ).const_mul _),
    integral_const_mul, hμ.2 K, hμ.2 T] at hh
  have hd : 0 < ((k+2 : ℕ) : ℝ) := by positivity
  change ((k+2 : ℕ) : ℝ) * afVolume K L C + t * (((k+2 : ℕ) : ℝ) * afVolume T L C) =
    ((k+2 : ℕ) : ℝ) * afVolume (K+t • T) L C at hh
  apply mul_left_cancel₀ hd.ne'
  linear_combination -hh

theorem afVolume_nonneg_of_measure {L : Body (k+2)} {μ : Measure (Sphere (k+2))}
    (hμ : IsMixedAreaMeasure (Fin.cons L C) μ) (K : Body (k+2)) : 0 ≤ afVolume K L C := by
  obtain ⟨x,hx⟩ := K.nonempty
  let P := K + pointBody (-x)
  have hzero : (0 : Space (k+2)) ∈ P := by
    exact ⟨x,hx,-x,rfl,add_neg_cancel x⟩
  have hn (u : Sphere (k+2)) : 0 ≤ sphereSupport P u := by
    simpa [sphereSupport, h] using le_support P (innerSL ℝ u.val) hzero
  have hpos := integral_nonneg (μ := μ) (f := fun u => sphereSupport P u) hn
  rw [hμ.2] at hpos
  change 0 ≤ ((k+2 : ℕ) : ℝ) * afVolume (K+pointBody (-x)) L C at hpos
  rw [afVolume_translate] at hpos
  exact nonneg_of_mul_nonneg_right hpos (by positivity)

private theorem slope {b c : ℝ} (hs : ∀ t : ℝ, 0 < t → 0 ≤ t*b + t^2*c) : 0 ≤ b := by
  apply le_of_tendsto_of_tendsto (f := fun _ : ℝ => 0) (g := fun t : ℝ => b+t*c)
    (b := 𝓝[>] (0 : ℝ)) tendsto_const_nhds
  · have hc : Continuous fun t : ℝ => b+t*c := by fun_prop
    simpa using (hc.continuousAt (x := 0)).continuousWithinAt.tendsto
  · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
    apply nonneg_of_mul_nonneg_right (a := t) _ ht
    nlinarith only [hs t ht]

private theorem tangent {p q r x y z : ℝ} (he : q^2 = p*r)
    (h : ∀ t : ℝ, 0 < t → (p+2*t*x+t^2*z)*r ≤ (q+t*y)^2) :
    x*r ≤ q*y := by
  have hs : 0 ≤ 2*(q*y-x*r) := by
    apply slope (c := y^2-z*r)
    intro t ht
    nlinarith only [h t ht, he]
  linarith

/-- Assuming only the area integral and the ordinary AF inequality, its positive
equality cases are exactly the proportional mixed area measures. -/
theorem equality_iff_proportional_measure
    (μ : Body (k+2) → Measure (Sphere (k+2)))
    (area : ∀ L, IsMixedAreaMeasure (Fin.cons L C) (μ L))
    (af : ∀ K L, afVolume K K C * afVolume L L C ≤ afVolume K L C ^ 2)
    (K L : Body (k+2)) (hp : 0 < afVolume K L C) :
    AFEqualityCase K L C ↔ ∃ a : ℝ≥0, 0 < a ∧ μ K = a • μ L := by
  let V := fun P Q => afVolume P Q C
  have symm (P Q) : V P Q = V Q P := afVolume_comm ..
  have lin (P Q T) {t : ℝ} (ht : 0 ≤ t) : V (P+t • T) Q = V P Q + t*V T Q :=
    afVolume_perturb (area Q) P T ht
  have swap (P Q T) {t : ℝ} (ht : 0 ≤ t) : V P (Q+t • T) = V P Q + t*V P T := by
    rw [symm, lin _ _ _ ht, symm Q P, symm T P]
  have step (P Q T) (he : V P Q ^ 2 = V P P * V Q Q) : V T P * V Q Q ≤ V P Q * V T Q := by
    apply tangent (z := V T T) he
    intro t ht
    have hh : V (P+t • T) (P+t • T) * V Q Q ≤ V (P+t • T) Q ^ 2 := af _ _
    rw [lin _ _ _ ht.le, lin _ _ _ ht.le, swap _ _ _ ht.le, swap _ _ _ ht.le, symm P T] at hh
    linarith only [hh]
  constructor
  · intro he
    change V K L ^ 2 = V K K * V L L at he
    have hq : 0 < V K L := hp
    have hr : 0 < V L L := by
      have hn : 0 ≤ V L L := afVolume_nonneg_of_measure (area L) L
      by_contra! h
      have hh := le_antisymm h hn
      rw [hh, mul_zero] at he
      nlinarith
    let a : ℝ≥0 := ⟨V K L / V L L, (div_pos hq hr).le⟩
    refine ⟨a, div_pos hq hr, ?_⟩
    letI := (area K).1
    letI := (area L).1
    apply measure_ext_support
    intro T
    rw [integral_smul_nnreal_measure, (area K).2, (area L).2]
    have h₁ := step K L T he
    have he' : V L K ^ 2 = V L L * V K K := by rw [symm L K, mul_comm, he]
    have h₂ := step L K T he'
    rw [symm L K] at h₂
    have h₃ := mul_le_mul_of_nonneg_right h₂ hr.le
    have hh : V K L * (V K L * V T L) ≤ V K L * (V T K * V L L) := by
      calc
        V K L * (V K L * V T L) = (V T L * V K K) * V L L := by
          linear_combination (V T L) * he
        _ ≤ _ := by simpa only [mul_assoc] using h₃
    have heq := le_antisymm h₁ (le_of_mul_le_mul_left hh hq)
    change ((k+2 : ℕ) : ℝ) * V T K = (V K L / V L L) * (((k+2 : ℕ) : ℝ) * V T L)
    field_simp
    exact heq
  · rintro ⟨a, -, ha⟩
    have ht (T) : V T K = (a:ℝ)*V T L := by
      have hh := (area K).2 T
      rw [ha, integral_smul_nnreal_measure, (area L).2] at hh
      apply mul_left_cancel₀ (show ((k+2 : ℕ) : ℝ) ≠ 0 by positivity)
      change (a:ℝ)*(((k+2 : ℕ) : ℝ)*V T L) = ((k+2 : ℕ) : ℝ)*V T K at hh
      linear_combination -hh
    change V K L ^ 2 = V K K * V L L
    rw [ht K]
    have hl := ht L
    rw [symm L K] at hl
    linear_combination V K L * hl

end AFEquality
