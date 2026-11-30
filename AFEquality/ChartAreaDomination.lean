/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FacetTraceRigidity

/-! Pointwise mixed-face inequalities imply domination of canonical mixed area measures. -/

noncomputable section
namespace AFEquality.FacetMatrix.SimpleFacetChart
open Set MeasureTheory
open scoped NNReal
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The canonical measure, indexed by the rays of any common simple refinement. -/
theorem canonical_area_on_chart (A : SimpleFacetChart (m+2) ι) (C : Fin (m+1) → Body (m+2))
    (pol : ∀ j, IsPolytope (C j)) (ref : ∀ j, faceRefines A.body (C j)) :
    (mixedAreaMeasure C).toMeasure = ∑ i,
      (mixedVolume (fun j => projectedFace (C j) (A.normal i))).toNNReal • Measure.dirac (A.normal i) := by
  classical
  let w (u : Sphere (m+2)) := mixedVolume (fun j => projectedFace (C j) u)
  have nn := (polytopal_face_weights_all_tests C pol).choose_spec.1
  let S := Finset.univ.image A.normal
  have sumEq (f : Sphere (m+2) → ℝ) : ∑ u ∈ S, f u = ∑ i, f (A.normal i) :=
    Finset.sum_image (fun _ _ _ _ eq => A.injective eq)
  have rep : IsMixedAreaMeasure C (weightedAtoms S w) := by
    refine ⟨inferInstance,fun T => ?_⟩
    rw [weightedAtoms_integral S w (fun u _ => nn u) (sphereSupport T),sumEq]
    exact mixedVolume_on_support_chart A.body A.normal (A.heights A.body) A.present A.centered
      A.injective (fun x hx => (A.simple x hx).1) C pol ref T
  rw [(mixedAreaMeasure_represents C).unique rep,weightedAtoms]
  exact Finset.sum_image (fun _ _ _ _ eq => A.injective eq)

def quadraticArea (D : Fin m → Body (m+3)) (P Q : Body (m+3)) : Measure (Sphere (m+3)) :=
  (mixedAreaMeasure (Fin.cons P (Fin.cons Q D))).toMeasure

def facePair (D : Fin m → Body (m+3)) (P Q : Body (m+3)) (u : Sphere (m+3)) : ℝ :=
  afVolume (projectedFace P u) (projectedFace Q u) (fun j => projectedFace (D j) u)

theorem facePair_eq_weight (D : Fin m → Body (m+3)) (P Q : Body (m+3)) (u : Sphere (m+3)) :
    mixedVolume (fun j => projectedFace ((Fin.cons P (Fin.cons Q D) : Fin (m+2) → Body (m+3)) j) u) =
      facePair D P Q u := by
  apply congrArg mixedVolume
  funext j
  exact Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j

theorem quadraticArea_le_of_facePair (A : SimpleFacetChart (m+3) ι) (D : Fin m → Body (m+3))
    (dpol : ∀ j, IsPolytope (D j)) (dref : ∀ j, faceRefines A.body (D j))
    (P Q : Body (m+3)) (pP : IsPolytope P) (pQ : IsPolytope Q)
    (rP : faceRefines A.body P) (rQ : faceRefines A.body Q)
    (localQ : ∀ i, facePair D P P (A.normal i) - 2*facePair D P Q (A.normal i) +
      facePair D Q Q (A.normal i) ≤ 0) :
    quadraticArea D P P + quadraticArea D Q Q ≤ quadraticArea D P Q + quadraticArea D P Q := by
  have rep (X Y : Body (m+3)) (pX : IsPolytope X) (pY : IsPolytope Y)
      (rX : faceRefines A.body X) (rY : faceRefines A.body Y) :
      quadraticArea D X Y = ∑ i, (facePair D X Y (A.normal i)).toNNReal • Measure.dirac (A.normal i) := by
    unfold quadraticArea
    rw [A.canonical_area_on_chart _ (Fin.cases pX (Fin.cases pY dpol)) (Fin.cases rX (Fin.cases rY dref))]
    simp only [facePair_eq_weight]
  rw [rep P P pP pP rP rP,rep Q Q pQ pQ rQ rQ,rep P Q pP pQ rP rQ,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← add_smul,← add_smul]
  have nn (X Y : Body (m+3)) : 0 ≤ facePair D X Y (A.normal i) :=
    afVolume_nonneg_of_measure (mixedAreaMeasure_represents _) _
  have h := localQ i
  have le : (facePair D P P (A.normal i)).toNNReal + (facePair D Q Q (A.normal i)).toNNReal ≤
      (facePair D P Q (A.normal i)).toNNReal + (facePair D P Q (A.normal i)).toNNReal := by
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_add,Real.coe_toNNReal _ (nn _ _)]
    linarith only [h]
  gcongr

end AFEquality.FacetMatrix.SimpleFacetChart
