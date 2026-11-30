/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FacetTraceRigidity
import AFEquality.SupportedSufficiency

noncomputable section
namespace AFEquality.FacetMatrix.SimpleFacetChart
open Set MeasureTheory
open scoped Pointwise RealInnerProductSpace NNReal
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Equal mixed area measures force agreement up to a translation on the
whole ball support once the null difference is linear at the chart normals. -/
theorem supported_translate_of_chart (A : SimpleFacetChart (m+2) ι) (C : Fin m → Body (m+2))
    (pC : ∀ j, IsPolytope (C j)) (rC : ∀ j, faceRefines A.body (C j)) (P Q : Body (m+2))
    (null : ∀ T, afVolume T P C = afVolume T Q C) (z : Space (m+2))
    (on : ∀ i, h P (A.normal i).val-h Q (A.normal i).val = ⟪(A.normal i).val,z⟫) :
    EqOn (sphereSupport P) (sphereSupport (Q+pointBody z))
      (mixedAreaMeasure (Fin.cons (ballBody _) C) : Measure _).support := by
  apply A.agree_on_ball_support_of_chart_normals C pC rC P (Q+pointBody z)
    (fun T => (null T).trans (afVolume_translate_right T Q C z).symm)
  intro i
  rw [h_add,h_point]
  linarith only [on i]

theorem area_eq_of_supported_translate (C : Fin m → Body (m+2)) (P Q : Body (m+2)) (z : Space (m+2))
    (on : EqOn (sphereSupport P) (sphereSupport (Q+pointBody z))
      (mixedAreaMeasure (Fin.cons (ballBody _) C) : Measure _).support) :
    (mixedAreaMeasure (Fin.cons P C)).toMeasure = (mixedAreaMeasure (Fin.cons Q C)).toMeasure := by
  let μ := fun T : Body (m+2) => (mixedAreaMeasure (Fin.cons T C)).toMeasure
  have area (T) : IsMixedAreaMeasure (Fin.cons T C) (μ T) := mixedAreaMeasure_represents _
  exact (area_eq_of_agree_on_ball_support μ area on).trans
    ((area_eq_iff_pairings (Q+pointBody z) Q C).mpr (fun T => afVolume_translate_right T Q C z))

/-- The supercritical null-measure support characterization on a positive
simple common normal fan, for arbitrary compact convex test bodies. -/
theorem positivePencil_area_iff_supported_translate (A : SimpleFacetChart (m+2) ι)
    (C : Fin m → Body (m+2)) (pen : ∀ j, A.positivePencil (C j)) (P Q : Body (m+2)) :
    (mixedAreaMeasure (Fin.cons P C)).toMeasure = (mixedAreaMeasure (Fin.cons Q C)).toMeasure ↔
    ∃ z, EqOn (sphereSupport P) (sphereSupport (Q+pointBody z))
      (mixedAreaMeasure (Fin.cons (ballBody _) C) : Measure _).support := by
  refine ⟨fun eq => ?_,fun ⟨z,on⟩ => area_eq_of_supported_translate C P Q z on⟩
  have null := (area_eq_iff_pairings P Q C).mp eq
  obtain ⟨z,on⟩ := A.translates_on_chart_normals C pen P Q null
  exact ⟨z,A.supported_translate_of_chart C (fun j => A.positivePencil_poly (pen j))
    (fun j => A.positivePencil_coarser (pen j)) P Q null z on⟩

/-- A positive AF equality case gives canonical area equality after one
positive dilation of the second body. -/
theorem area_eq_after_dilation (C : Fin m → Body (m+2)) (P Q : Body (m+2))
    (pos : 0 < afVolume P Q C) (eq : AFEqualityCase P Q C) :
    ∃ a : ℝ, 0 < a ∧ (mixedAreaMeasure (Fin.cons P C)).toMeasure =
      (mixedAreaMeasure (Fin.cons (a • Q) C)).toMeasure := by
  let μ := fun T : Body (m+2) => (mixedAreaMeasure (Fin.cons T C)).toMeasure
  have area (T) : IsMixedAreaMeasure (Fin.cons T C) (μ T) := mixedAreaMeasure_represents _
  obtain ⟨a,ha,e⟩ := (equality_iff_proportional_measure μ area (fun S T => AFEquality.alexandrov_fenchel m S T C)
    P Q pos).mp eq
  refine ⟨a,ha,(area_eq_iff_pairings P ((a:ℝ) • Q) C).mpr (fun T => ?_)⟩
  have scale : afVolume ((a:ℝ) • Q) T C = (a:ℝ)*afVolume Q T C := by
    have v := afVolume_perturb (area T) 0 Q a.coe_nonneg
    have zero : afVolume 0 T C = 0 := mixedVolume_point 0 0 (by simp [pointBody]; rfl)
    simpa only [zero_add,zero] using v
  have h := (area P).2 T
  rw [e,integral_smul_nnreal_measure,(area Q).2] at h
  change (a:ℝ)*(((m+2:ℕ):ℝ)*afVolume T Q C) = ((m+2:ℕ):ℝ)*afVolume T P C at h
  rw [afVolume_comm T ((a:ℝ) • Q),scale,afVolume_comm Q T]
  apply mul_left_cancel₀ (show ((m+2:ℕ):ℝ) ≠ 0 by positivity)
  linear_combination -h

theorem equality_of_supported_homothety (C : Fin m → Body (m+2)) (P Q : Body (m+2)) {a : ℝ}
    (ha : 0 < a) (z : Space (m+2)) (on : EqOn (sphereSupport P) (sphereSupport (a • Q+pointBody z))
      (mixedAreaMeasure (Fin.cons (ballBody _) C) : Measure _).support) : AFEqualityCase P Q C := by
  apply supported_decomposition_implies_equality C
  refine ⟨a,ha,z,0,Fin.elim0,Fin.elim0,(fun i => i.elim0),?_⟩
  simpa using on

theorem positivePencil_equality_iff_supported_homothety (A : SimpleFacetChart (m+2) ι)
    (C : Fin m → Body (m+2)) (pen : ∀ j, A.positivePencil (C j)) (P Q : Body (m+2))
    (pos : 0 < afVolume P Q C) :
    AFEqualityCase P Q C ↔ ∃ (a : ℝ), 0 < a ∧ ∃ z, EqOn (sphereSupport P) (sphereSupport (a • Q+pointBody z))
      (mixedAreaMeasure (Fin.cons (ballBody _) C) : Measure _).support := by
  refine ⟨fun eq => ?_, fun ⟨a,ha,z,on⟩ => equality_of_supported_homothety C P Q ha z on⟩
  obtain ⟨a,ha,e⟩ := area_eq_after_dilation C P Q pos eq
  exact ⟨a,ha,(A.positivePencil_area_iff_supported_translate C pen P (a • Q)).mp e⟩

end AFEquality.FacetMatrix.SimpleFacetChart
