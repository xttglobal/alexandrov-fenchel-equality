/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.EqualityCriterion

/-! Degenerate pairs in the radical of the AF form. -/

noncomputable section

namespace AFEquality

open MeasureTheory
open scoped NNReal

variable {k : ℕ} {C : Fin k → Body (k+2)}

theorem afVolume_add_of_measure {L : Body (k+2)} {μ : Measure (Sphere (k+2))}
    (hμ : IsMixedAreaMeasure (Fin.cons L C) μ) (P Q : Body (k+2)) :
    afVolume (P+Q) L C = afVolume P L C + afVolume Q L C := by
  simpa using afVolume_perturb hμ P Q (t := 1) zero_le_one

theorem zero_area_of_ball_pairing {L : Body (k+2)} {μ : Measure (Sphere (k+2))}
    (hμ : IsMixedAreaMeasure (Fin.cons L C) μ) (he : afVolume (ballBody _) L C = 0) :
    μ = 0 := by
  letI := hμ.1
  have hh := hμ.2 (ballBody _)
  have hB (u : Sphere (k+2)) : sphereSupport (ballBody _) u = 1 := h_unitBall u
  simp_rw [hB] at hh
  change _ = ((k+2 : ℕ) : ℝ) * afVolume (ballBody _) L C at hh
  rw [he,mul_zero,integral_const] at hh
  apply Measure.measure_univ_eq_zero.mp
  have hz : (μ Set.univ).toReal = 0 := by simpa [measureReal_def] using hh
  exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top μ Set.univ)

/-- Under the ordinary AF inequality and mixed area integral, two degenerate bodies
give the same measure when placed in the free slot. -/
theorem degeneratePair_equal_measures (μ : Body (k+2) → Measure (Sphere (k+2)))
    (area : ∀ P, IsMixedAreaMeasure (Fin.cons P C) (μ P))
    (af : ∀ P Q, afVolume P P C * afVolume Q Q C ≤ afVolume P Q C ^ 2)
    {M N : Body (k+2)} (hd : DegeneratePair C M N) : μ M = μ N := by
  let B := ballBody (k+2)
  let V := fun P Q => afVolume P Q C
  have comm (P Q) : V P Q = V Q P := afVolume_comm ..
  have add₁ (P Q T) : V (P+Q) T = V P T + V Q T :=
    afVolume_add_of_measure (area T) P Q
  have add₂ (P Q T) : V P (Q+T) = V P Q + V P T := by
    rw [comm, add₁, comm Q, comm T]
  have nn (P Q) : 0 ≤ V P Q := afVolume_nonneg_of_measure (area Q) P
  have hmn : V M N = 0 := hd.2.1
  have hc : V M B = V N B := hd.2.2
  have hb : V B M = V B N := (comm B M).trans (hc.trans (comm N B))
  rcases (nn B M).eq_or_lt with hz | hp
  · rw [zero_area_of_ball_pairing (area M) hz.symm,
      zero_area_of_ball_pairing (area N) (hz.trans hb).symm]
  let s := V B B + 2*V B M
  have hs : 0 < s := by dsimp [s]; linarith [nn B B]
  have cross : V (B+M) (B+N) = s := by
    rw [add₁, add₂, add₂, hmn, comm M B, ← hb]
    dsimp [s]
    ring
  have left : V (B+M) (B+M) = s+V M M := by
    rw [add₁, add₂, add₂, comm M B]
    dsimp [s]
    ring
  have right : V (B+N) (B+N) = s+V N N := by
    rw [add₁, add₂, add₂, comm N B, ← hb]
    dsimp [s]
    ring
  have haf : V (B+M) (B+M) * V (B+N) (B+N) ≤ V (B+M) (B+N)^2 := af _ _
  rw [cross,left,right] at haf
  have zeroSum : V M M + V N N ≤ 0 := by
    apply le_of_mul_le_mul_left (a := s) _ hs
    nlinarith only [haf, mul_nonneg (nn M M) (nn N N)]
  have hm : V M M = 0 := by linarith [nn M M, nn N N]
  have hn : V N N = 0 := by linarith [nn M M, nn N N]
  have e : AFEqualityCase (B+M) (B+N) C := by
    change V (B+M) (B+N)^2 = V (B+M) (B+M) * V (B+N) (B+N)
    rw [cross,left,right,hm,hn]
    ring
  obtain ⟨a,-,ha⟩ := (equality_iff_proportional_measure μ area af (B+M) (B+N)
    (show 0 < V (B+M) (B+N) by rwa [cross])).mp e
  have pair (T) : V T (B+M) = (a:ℝ) * V T (B+N) := by
    have he := (area (B+M)).2 T
    rw [ha, integral_smul_nnreal_measure, (area (B+N)).2] at he
    apply mul_left_cancel₀ (show ((k+2 : ℕ) : ℝ) ≠ 0 by positivity)
    change (a:ℝ)*(((k+2 : ℕ) : ℝ)*V T (B+N)) = ((k+2 : ℕ) : ℝ)*V T (B+M) at he
    linear_combination -he
  have sb := pair B
  rw [add₂,add₂,← hb] at sb
  have ha1 : (a:ℝ) = 1 := by
    apply mul_right_cancel₀ (show V B B + V B M ≠ 0 by linarith [nn B B])
    simpa only [one_mul] using sb.symm
  letI := (area M).1
  letI := (area N).1
  apply measure_ext_support
  intro T
  rw [(area M).2, (area N).2]
  have hh := pair T
  rw [ha1,one_mul,add₂,add₂] at hh
  exact congrArg (fun z : ℝ => ((k+2 : ℕ) : ℝ)*z) (add_left_cancel hh)

end AFEquality
