/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FacePatchTransfer
import AFEquality.WeakContinuity
import AFEquality.AtomicSupport
import AFEquality.FacetWeightsAll
import AFEquality.NormalTube

/-! An upper bound on diagonal area whenever the entire reverse spherical
image is covered by finitely many balls. -/
noncomputable section
namespace AFEquality
open Set MeasureTheory
open scoped NNReal Classical
variable {m : ℕ}

private theorem weightedAtoms_real_apply (S : Finset (Sphere (m+2))) (w : Sphere (m+2) → ℝ)
    (hw : ∀ u, 0 ≤ w u) {A : Set (Sphere (m+2))} (hA : MeasurableSet A) :
    (weightedAtoms S w).real A = ∑ u ∈ S.filter (· ∈ A), w u := by
  classical
  rw [weightedAtoms,measureReal_def,Measure.finsetSum_apply,ENNReal.toReal_sum
    (fun u _ => measure_ne_top ((w u).toNNReal • Measure.dirac u) A),Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : u ∈ A
  · simp [Measure.smul_apply,Measure.dirac_apply_of_mem hu,hu,Real.coe_toNNReal _ (hw u)]
  · simp [Measure.smul_apply,Measure.dirac_apply' _ hA,hu]

private theorem diagonal_polytopal_real_apply (P : Body (m+2)) (hp : IsPolytope P) :
    ∃ S : Finset (Sphere (m+2)), ∀ A : Set (Sphere (m+2)), MeasurableSet A →
      (mixedAreaMeasure (fun _ => P) : Measure _).real A =
        ∑ u ∈ S.filter (· ∈ A), exposedFaceArea P u := by
  classical
  obtain ⟨S,hn,_,hform⟩ := polytopal_face_weights_all_tests
    (fun _ : Fin (m+1) => P) (fun _ => hp)
  simp_rw [mixedVolume_self,projectedFace_volume] at hn hform
  have hr : IsMixedAreaMeasure (fun _ : Fin (m+1) => P) (weightedAtoms S (exposedFaceArea P)) :=
    ⟨inferInstance,fun K => (weightedAtoms_integral S _ (fun u _ => hn u) (sphereSupport K)).trans (hform K)⟩
  refine ⟨S,fun A hA => ?_⟩
  rw [(mixedAreaMeasure_represents (fun _ : Fin (m+1) => P)).unique hr]
  exact weightedAtoms_real_apply _ _ hn hA

theorem diagonal_area_facePatch_ball_cover (K : Body (m+2)) {b : ℕ} (c : Fin b → Space (m+2))
    {r : ℝ} (hr : 0 < r) :
    (mixedAreaMeasure (fun _ => K) : Measure _).real (facePatch K (⋃ i, Metric.ball (c i) r)) ≤
      b * ((3*r)^(m+2) * volume.real (Metric.closedBall (0 : Space (m+2)) 1)) / r := by
  let ν := fun L : Body (m+2) => mixedAreaMeasure (fun _ : Fin (m+1) => L)
  have hc : Continuous ν := (continuous_mixedArea_family _ mixedAreaMeasure_represents).comp
    (continuous_pi fun _ => continuous_id)
  apply facePatch_bound_of_dense_polytopes ν hc (isOpen_iUnion fun _ => Metric.isOpen_ball)
    (by positivity) _ K
  intro P hp
  let A := facePatch P (⋃ i, Metric.ball (c i) r)
  have hA : MeasurableSet A := (isOpen_facePatch P (isOpen_iUnion fun _ => Metric.isOpen_ball)).measurableSet
  obtain ⟨S,hS⟩ := diagonal_polytopal_real_apply P hp
  change (mixedAreaMeasure (fun _ => P) : Measure _).real A ≤ _
  rw [hS A hA,le_div_iff₀ hr,mul_comm]
  apply sum_exposedFaceArea_le_cover P _ c hr
  intro u hu
  have hmem : u ∈ A := (Finset.mem_filter.mp hu).2
  exact Subset.trans hmem (iUnion_mono fun _ => Metric.ball_subset_closedBall)

end AFEquality
