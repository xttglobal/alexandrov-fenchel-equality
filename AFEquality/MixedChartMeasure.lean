/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.DiagonalChartMeasure
import AFEquality.AreaPolarization

/-! The mixed gnomonic chart formula for arbitrary compact convex bodies. -/

noncomputable section
namespace AFEquality.Extrusion
open Set MeasureTheory Function
open scoped NNReal ENNReal

private theorem chart_sum {n : ℕ} (i : Fin (n+1)) {ι : Type*}
    (I : Finset ι) (D : ι → Body (n+1)) :
    (∑ j ∈ I, chartFunction i (D j)) = chartFunction i (∑ j ∈ I, D j) := by
  classical
  induction I using Finset.induction_on with
  | empty => ext x; simp [chartFunction]
  | insert a I ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,ih]
    ext x
    exact (h_add ..).symm

/-- The polarization of Alexandrov's Monge–Ampère mass equals the
canonical mixed area measure weighted by the chart coordinate. -/
theorem mixed_chart_measure_open {m : ℕ} (i : Fin (m+2)) (C : Fin (m+1) → Body (m+2))
    {D : Set (Space (m+1))} (hd : IsOpen D) :
    mixedMongeAmpereMass univ D (fun j => chartFunction i (C j)) =
      (chartWeightedMeasure i (mixedAreaMeasure C) : Measure _).real (gnomonic i '' D) := by
  classical
  let G := gnomonic i '' D
  let μ (B : Fin (m+1) → Body (m+2)) : Measure (Sphere (m+2)) := mixedAreaMeasure B
  let F (B : Fin (m+1) → Body (m+2)) := (chartWeightedMeasure i (mixedAreaMeasure B) : Measure _).real G
  let w (u : Sphere (m+2)) : ℝ≥0∞ := chartWeight i u
  have add (B : Fin (m+1) → Body (m+2)) (j : Fin (m+1)) (K L : Body (m+2)) :
      F (update B j (K+L)) = F (update B j K) + F (update B j L) := by
    have h := mixedArea_update_summand μ mixedAreaMeasure_represents (update B j K) j 1 L
    simp only [update_self,one_smul,update_idem] at h
    change ((μ (update B j (K+L))).withDensity w).real G = _
    rw [h,withDensity_add_measure]
    exact measureReal_add_apply (measure_ne_top (chartWeightedMeasure i (mixedAreaMeasure (update B j K)) : Measure _) G)
      (measure_ne_top (chartWeightedMeasure i (mixedAreaMeasure (update B j L)) : Measure _) G)
  have sym (B : Fin (m+1) → Body (m+2)) (σ : Equiv.Perm (Fin (m+1))) : F (B ∘ σ) = F B := by
    have eq : μ (B ∘ σ) = μ B := by
      apply (mixedAreaMeasure_represents (B ∘ σ)).unique
      refine ⟨(mixedAreaMeasure_represents B).1,fun K => ?_⟩
      rw [(mixedAreaMeasure_represents B).2]
      unfold mixedVolume
      rw [List.ofFn_cons,List.ofFn_cons,volumeDifferences_perm ((σ.ofFn_comp_perm B).cons K)]
    change ((μ (B ∘ σ)).withDensity w).real G = ((μ B).withDensity w).real G
    rw [eq]
  have diag (P : Body (m+2)) : mongeAmpereMass univ D (chartFunction i P) = F (fun _ => P) :=
    congrArg ENNReal.toReal (diagonal_chart_measure_open i P hd)
  change _ = F C
  unfold mixedMongeAmpereMass
  simp_rw [chart_sum,diag]
  rw [symmetric_additive_polarization F add sym C]
  field_simp

end AFEquality.Extrusion
