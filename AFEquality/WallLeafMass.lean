/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MixedHessianTrace
import AFEquality.FacePatches

/-! Alexandrov's chart formula on thin sets and replacement by a body with
the same projected exposed faces there. -/

noncomputable section
namespace AFEquality.Extrusion
open Set MeasureTheory Function
open scoped RealInnerProductSpace Pointwise NNReal ENNReal

variable {m : ℕ}

private theorem leaf_face_normal {n : ℕ} (i : Fin (n+1)) (K : Body (n+1)) (x : Space n) :
    exposedFace K (gnomonic i x).val = exposedFace K (chartVector i x) := by
  have neg : (gnomonic i x).val i < 0 := (gnomonicHomeomorph i x).property
  have e := chartVector_scaled i neg
  change (-((gnomonic i x).val i)) • chartVector i (chartInverse i (gnomonic i x)) = _ at e
  rw [chartInverse_gnomonic] at e
  rw [← e]
  ext z
  change (z ∈ K ∧ ⟪_ • _,z⟫ = h K (_ • _)) ↔ _
  rw [real_inner_smul_left,h_smul_normal K _ (neg_pos.mpr neg).le]
  exact and_congr_right fun _ => mul_right_inj' (neg_pos.mpr neg).ne'

/-- Outer regularity and upper semicontinuity of the slopes extend the open-set
identity to the outer measures of arbitrary sets, including planar patches. -/
theorem diagonal_bodyChartMeasure (i : Fin (m+2)) (K : Body (m+2)) (D : Set (Space (m+1))) :
    bodyChartMeasure i (fun _ => K) D = volume (euclideanSlopes (chartFunction i K) D) := by
  let μ := bodyChartMeasure i (fun _ => K)
  let slopes := euclideanSlopes (chartFunction i K)
  have onOpen (U) (ho : IsOpen U) : μ U = volume (slopes U) := by
    change _ = volume (euclideanSlopes (chartFunction i K) U)
    rw [diagonal_chart_measure_open i K ho]
    exact (measurableEmbedding_gnomonic i).comap_apply _ U
  change μ D = volume (slopes D)
  apply le_antisymm
  · rw [(slopes D).measure_eq_iInf_isOpen volume]
    refine le_iInf₂ fun H hin => le_iInf fun hH => ?_
    let O := gnomonic i ⁻¹' facePatch K (dropCoordinate i ⁻¹' H)
    have ho : IsOpen O := (isOpen_facePatch K
      (hH.preimage (dropCoordinate i).continuous_of_finiteDimensional)).preimage (continuous_gnomonic i)
    have sub : D ⊆ O := by
      intro x hx z hz
      rw [leaf_face_normal] at hz
      exact hin ⟨x,hx,(subgrad_chartFunction_iff i K x _).mpr ⟨z,hz,rfl⟩⟩
    refine (measure_mono sub).trans ((onOpen O ho).le.trans (measure_mono ?_))
    rintro _ ⟨x,hx,hp⟩
    obtain ⟨z,hz,rfl⟩ := (subgrad_chartFunction_iff i K x _).mp hp
    exact hx ((leaf_face_normal i K x).symm ▸ hz)
  · rw [D.measure_eq_iInf_isOpen μ]
    refine le_iInf₂ fun U hin => le_iInf fun hopen => ?_
    rw [onOpen U hopen]
    exact measure_mono fun p ⟨x,hx,hp⟩ => ⟨x,hin hx,hp⟩

def chartSlopeFiber {n : ℕ} (i : Fin (n+1)) (K : Body (n+1)) (x : Space n) :=
  dropCoordinate i '' exposedFace K (chartVector i x)

private theorem fiber_add {n : ℕ} (i : Fin (n+1)) (P Q : Body (n+1)) (x : Space n) :
    chartSlopeFiber i (P+Q) x = chartSlopeFiber i P x + chartSlopeFiber i Q x := by
  simp only [chartSlopeFiber,exposedFace_add,Set.image_add]

theorem bodyChartMeasure_perm (i : Fin (m+2)) (D : Fin (m+1) → Body (m+2))
    (σ : Equiv.Perm (Fin (m+1))) : bodyChartMeasure i (D ∘ σ) = bodyChartMeasure i D := by
  have e : (mixedAreaMeasure (D ∘ σ)).toMeasure = (mixedAreaMeasure D).toMeasure := by
    apply (mixedAreaMeasure_represents _).unique
    refine ⟨(mixedAreaMeasure_represents D).1,fun K => ?_⟩
    rw [(mixedAreaMeasure_represents D).2]
    unfold mixedVolume
    rw [List.ofFn_cons,List.ofFn_cons,volumeDifferences_perm ((σ.ofFn_comp_perm D).cons K)]
  unfold bodyChartMeasure chartWeightedMeasure
  simp only [e]

private theorem bodyChart_polar (i : Fin (m+2)) (C : Fin (m+1) → Body (m+2)) (D : Set (Space (m+1))) :
    (∑ I : Finset (Fin (m+1)), (-1:ℝ)^(m+1-I.card) *
      (bodyChartMeasure i (fun _ => ∑ j ∈ I, C j)).real D) =
        ((m+1).factorial : ℝ) * (bodyChartMeasure i C).real D := by
  classical
  apply symmetric_additive_polarization (fun B => (bodyChartMeasure i B).real D) _ _ C
  · intro B j P Q
    let μ := fun A : Fin (m+1) → Body (m+2) => (mixedAreaMeasure A).toMeasure
    have h := mixedArea_update_summand μ mixedAreaMeasure_represents (update B j P) j 1 Q
    simp only [update_self,one_smul,update_idem] at h
    have eq : bodyChartMeasure i (update B j (P+Q)) =
        bodyChartMeasure i (update B j P) + bodyChartMeasure i (update B j Q) := by
      let w := fun u : Sphere (m+2) => (chartWeight i u : ℝ≥0∞)
      change ((μ _).withDensity w).comap _ = ((μ _).withDensity w).comap _ + ((μ _).withDensity w).comap _
      rw [h,withDensity_add_measure,(measurableEmbedding_gnomonic i).comap_add]
    rw [eq,measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _)]
  · intro B σ
    rw [bodyChartMeasure_perm]

/-- Equality of individual slope fibers on a set suffices to replace all
entries in the mixed measure on that set. -/
theorem bodyChartMeasure_eq_of_slopeFibers (i : Fin (m+2)) (C B : Fin (m+1) → Body (m+2))
    {D : Set (Space (m+1))} (eq : ∀ j x, x ∈ D → chartSlopeFiber i (C j) x = chartSlopeFiber i (B j) x) :
    bodyChartMeasure i C D = bodyChartMeasure i B D := by
  classical
  have add (I : Finset (Fin (m+1))) (x) (hx : x ∈ D) :
      chartSlopeFiber i (∑ j ∈ I, C j) x = chartSlopeFiber i (∑ j ∈ I, B j) x := by
    induction I using Finset.induction_on with
    | empty => simp
    | insert j I hj ih => simp only [Finset.sum_insert hj,fiber_add,eq j x hx,ih]
  have diag (I : Finset (Fin (m+1))) :
      bodyChartMeasure i (fun _ => ∑ j ∈ I, C j) D = bodyChartMeasure i (fun _ => ∑ j ∈ I, B j) D := by
    rw [diagonal_bodyChartMeasure,diagonal_bodyChartMeasure]
    congr 1
    ext p
    change (∃ x ∈ D, innerSL ℝ p ∈ _) ↔ ∃ x ∈ D, innerSL ℝ p ∈ _
    simp only [subgrad_chartFunction_iff]
    exact exists_congr fun x => and_congr_right fun hx => Set.ext_iff.mp (add I x hx) p
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m+1)) : ((m+1).factorial : ℝ) ≠ 0)
  change _ * (bodyChartMeasure i C).real D = _ * (bodyChartMeasure i B).real D
  rw [← bodyChart_polar,← bodyChart_polar]
  simp only [Measure.real,diag]

end AFEquality.Extrusion
