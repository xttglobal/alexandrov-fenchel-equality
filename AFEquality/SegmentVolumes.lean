/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SegmentInequality
import AFEquality.CenteredTests
import AFEquality.LinearImages

/-! Determinants and mixed volumes of ordered segment families. -/
noncomputable section
namespace AFEquality
open Set MeasureTheory Module
open scoped Pointwise

private def coordSegment (n : ℕ) (i : Fin n) : Body n :=
  segmentBody 0 (EuclideanSpace.single i (1 : ℝ))

private theorem coordSegment_axis (n : ℕ) (i : Fin (n+1)) :
    coordSegment (n+1) i = Extrusion.axisSegment i 1 := by
  apply SetLike.coe_injective
  let A := LinearMap.toSpanSingleton ℝ (Space (n+1)) (EuclideanSpace.single i (1 : ℝ))
  change segment ℝ 0 (EuclideanSpace.single i 1) = A '' Icc (0 : ℝ) 1
  rw [← (segment_eq_Icc (show (0 : ℝ) ≤ 1 from zero_le_one))]
  simpa [A] using (image_segment ℝ A.toAffineMap 0 1).symm

private theorem coordSegment_drop (n : ℕ) (j : Fin n) :
    Extrusion.project 0 (coordSegment (n+1) j.succ) = coordSegment n j := by
  apply SetLike.coe_injective
  have hd : Extrusion.dropCoordinate 0 (EuclideanSpace.single j.succ (1 : ℝ)) =
      EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [Extrusion.dropCoordinate]
  change Extrusion.dropCoordinate 0 '' segment ℝ 0 (EuclideanSpace.single j.succ 1) =
    segment ℝ 0 (EuclideanSpace.single j 1)
  simpa [hd] using image_segment ℝ (Extrusion.dropCoordinate 0).toAffineMap
    (0 : Space (n+1)) (EuclideanSpace.single j.succ (1 : ℝ))

private theorem volume_emptyCoordinates : (volume : Measure (Space 0)) univ = 1 := by
  have hp := (PiLp.volume_preserving_ofLp (Fin 0)).measure_preimage (MeasurableSet.univ :
    MeasurableSet (univ : Set (Fin 0 → ℝ))).nullMeasurableSet
  change (volume : Measure (Space 0)) univ = (volume : Measure (Fin 0 → ℝ)) univ at hp
  rw [Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ), Measure.dirac_apply_of_mem (mem_univ _)] at hp
  exact hp

private theorem mixedVolume_coordSegments (n : ℕ) :
    (n.factorial : ℝ) * mixedVolume (coordSegment n) = 1 := by
  induction n with
  | zero =>
    have he : ((0 : Body 0) : Set (Space 0)) = univ := by
      ext x
      simp [Subsingleton.elim x 0]
    simp [mixedVolume, volumeDifferences, bodyVolume, Measure.real, he, volume_emptyCoordinates]
  | succ n ih =>
    have he : Fin.cons (Extrusion.axisSegment 0 1) (fun j => coordSegment (n+1) j.succ) =
        coordSegment (n+1) := by
      funext i
      exact Fin.cases (coordSegment_axis n 0).symm (fun _ => rfl) i
    have h := Extrusion.mixedVolume_axisSegment 0 1 (fun j => coordSegment (n+1) j.succ)
    rw [he, show Extrusion.project 0 ∘ (fun j : Fin n => coordSegment (n+1) j.succ) =
      coordSegment n from funext (coordSegment_drop n)] at h
    simp only [NNReal.coe_one, one_mul] at h
    rw [Nat.factorial_succ, Nat.cast_mul]
    linear_combination (n.factorial : ℝ) * h + ih

/-- The volume polarization of segments based at the origin is the absolute
determinant of the linear map carrying the coordinate directions to their
endpoints, divided by the dimension factorial. Singular maps are allowed. -/
theorem factorial_mixedVolume_linearImage_segments {n : ℕ} (A : Space n →ₗ[ℝ] Space n) :
    (n.factorial : ℝ) * mixedVolume (fun i => segmentBody 0 (A (EuclideanSpace.single i 1))) =
      |LinearMap.det A| := by
  have he : (fun i => segmentBody 0 (A (EuclideanSpace.single i 1))) =
      linearImage A ∘ coordSegment n := by
    funext i
    apply SetLike.coe_injective
    simpa [segmentBody,linearImage,coordSegment] using
      (image_segment ℝ A.toAffineMap 0 (EuclideanSpace.single i 1)).symm
  rw [he,mixedVolume_linearImage, mul_left_comm, mixedVolume_coordSegments, mul_one]

/-- An ordered tuple of segments with independent displacement vectors has
strictly positive mixed volume, wherever the individual segments are based. -/
theorem mixedVolume_segments_pos {n : ℕ} (a b : Fin n → Space n)
    (hi : LinearIndependent ℝ (fun i => b i-a i)) :
    0 < mixedVolume (fun i => segmentBody (a i) (b i)) := by
  let B := basisOfLinearIndependentOfCardEqFinrank' (fun i => b i-a i) hi
    (by simp : Fintype.card (Fin n) = finrank ℝ (Space n))
  let E := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.equiv B (Equiv.refl _)
  have hE (i : Fin n) : E (EuclideanSpace.single i 1) = b i-a i := by
    have h := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.equiv_apply i B (Equiv.refl _)
    change E ((EuclideanSpace.basisFun (Fin n) ℝ) i) = B i at h
    rw [EuclideanSpace.basisFun_apply] at h
    exact h.trans (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' (K := ℝ)
      (fun j => b j-a j) hi (by simp : Fintype.card (Fin n) = finrank ℝ (Space n))) i)
  have detpos : 0 < |LinearMap.det E.toLinearMap| :=
    abs_pos.mpr (by rw [← LinearEquiv.coe_det]; exact (E.det).ne_zero)
  have h := factorial_mixedVolume_linearImage_segments E.toLinearMap
  change n.factorial * mixedVolume (fun i => segmentBody 0 (E (EuclideanSpace.single i 1))) = _ at h
  simp_rw [hE] at h
  have hp := pos_of_mul_pos_right (h.symm ▸ detpos) (by positivity : (0:ℝ) ≤ n.factorial)
  have ht (i : Fin n) : segmentBody (a i) (b i) =
      segmentBody 0 (b i-a i) + pointBody (a i) := by
    apply SetLike.coe_injective
    change segment ℝ (a i) (b i) = segment ℝ 0 (b i-a i) + {a i}
    rw [add_comm,Set.singleton_add]
    change _ = a i +ᵥ segment ℝ (0 : Space n) (b i-a i)
    rw [vadd_segment]
    simp
  simp_rw [ht]
  unfold mixedVolume at hp ⊢
  rwa [volumeDifferences_translate_references]

end AFEquality
