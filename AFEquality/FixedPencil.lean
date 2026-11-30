/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Auxiliary

/-! The polytopal shell increment on a common finite set of normal directions. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory Metric
open scoped Pointwise Topology RealInnerProductSpace
variable {m : ℕ}

theorem continuous_body_dilation (K : Body m) : Continuous fun r : ℝ ↦ r • K := by
  obtain ⟨M,hM,hbound⟩ := K.isBounded.exists_pos_norm_le
  have hdist (s t : ℝ) (x : Space m) (hx : x ∈ K) :
      dist (s • x) (t • x) ≤ M * dist s t := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (hbound x hx) dist_nonneg).trans_eq (mul_comm _ _)
  have hLip : LipschitzWith ⟨M,hM.le⟩ (fun r : ℝ ↦ r • K) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    apply hausdorffDist_le_of_mem_dist (mul_nonneg hM.le dist_nonneg)
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨t • x, smul_mem_smul_set hx, hdist s t x hx⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨s • x, smul_mem_smul_set hx, (hdist t s x hx).trans_eq (by rw [dist_comm t s])⟩
  exact hLip.continuous

/-- The projected-face volume on a positive pencil is continuous on every
closed interval of positive parameters. -/
theorem intervalIntegrable_projectedFace_pencil (K P : Body (m+1)) (u : Sphere (m+1))
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    IntervalIntegrable (fun r : ℝ ↦ bodyVolume (projectedFace (K+r • P) u)) volume s t := by
  have hc : Continuous (fun r : ℝ ↦ bodyVolume (projectedFace K u+r • projectedFace P u)) :=
    (continuous_bodyVolume m).comp ((continuous_body_add m).comp
      (continuous_const.prodMk (continuous_body_dilation (projectedFace P u))))
  apply ContinuousOn.intervalIntegrable_of_Icc hst
  apply hc.continuousOn.congr
  intro r hr
  change bodyVolume (projectedFace (K+r • P) u) = bodyVolume (projectedFace K u+r • projectedFace P u)
  rw [projectedFace_add,projectedFace_smul P u (hs.trans_le hr.1)]

/-- The exact shell increment evaluated on the fixed normal set of any polytope
refining both summands. This same set can be used after changing base bodies. -/
theorem facet_pencil_volume_increment_fixedNormals {A K P : Body (m+1)}
    (hA : IsPolytope A) (hK : IsPolytope K) (hP : IsPolytope P)
    (hK₀ : (0 : Space (m+1)) ∈ interior (K : Set _))
    (hP₀ : (0 : Space (m+1)) ∈ interior (P : Set _))
    (hAK : faceRefines A K) (hAP : faceRefines A P) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    bodyVolume (K+t • P) - bodyVolume (K+s • P) =
      ∑ u ∈ polytopeNormals A hA, h P u.val * ∫ r in s..t, bodyVolume (projectedFace (K+r • P) u) := by
  classical
  obtain ⟨p,hp,hinc⟩ := facet_pencil_volume_increment hK hP hK₀ hP₀
  rw [hinc s t hs hst]
  apply sum_faces_eq_sum_polytopeNormals (hK.add hP) hA p hp
    (fun u ↦ h P u.val * ∫ r in s..t, bodyVolume (projectedFace (K+r • P) u))
  intro u hn
  have hex : ∃ r ∈ Ioo s t, bodyVolume (projectedFace (K+r • P) u) ≠ 0 := by
    by_contra! hall
    have hz : (∫ r in s..t, bodyVolume (projectedFace (K+r • P) u)) = ∫ _ in s..t, (0 : ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le hst (fun {r} hr ↦ hall r hr)
    exact hn (by simp [hz])
  obtain ⟨r,hr,ha⟩ := hex
  have hr₀ := hs.trans hr.1
  refine ⟨K+r • P,?_,?_,hAK.add (hAP.smul hr₀.le),ha⟩
  · apply interior_mono (s := (K : Set (Space (m+1)))) _ hK₀
    intro x hx
    exact ⟨x,hx,r • (0 : Space (m+1)),smul_mem_smul_set (interior_subset hP₀),by simp⟩
  · intro u v he
    exact (exposedFace_pencil_eq_iff K P u v hr₀).mpr he

/-- Subtype-indexed version for taking finite differences of the whole shell. -/
theorem facet_pencil_volume_increment_fixedNormals_subtype {A K P : Body (m+1)}
    (hA : IsPolytope A) (hK : IsPolytope K) (hP : IsPolytope P)
    (hK₀ : (0 : Space (m+1)) ∈ interior (K : Set _))
    (hP₀ : (0 : Space (m+1)) ∈ interior (P : Set _))
    (hAK : faceRefines A K) (hAP : faceRefines A P) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    bodyVolume (K+t • P) - bodyVolume (K+s • P) = ∑ u : polytopeNormals A hA,
      h P u.val.val * ∫ r in s..t, bodyVolume (projectedFace (K+r • P) u.val) := by
  rw [Finset.sum_coe_sort (polytopeNormals A hA)
    (fun u ↦ h P u.val * ∫ r in s..t, bodyVolume (projectedFace (K+r • P) u))]
  exact facet_pencil_volume_increment_fixedNormals hA hK hP hK₀ hP₀ hAK hAP hs hst

/-- Equivalently, volume is the integral of the total support-weighted face
area over the parameter interval. -/
theorem facet_pencil_volume_increment_integral_sum {A K P : Body (m+1)}
    (hA : IsPolytope A) (hK : IsPolytope K) (hP : IsPolytope P)
    (hK₀ : (0 : Space (m+1)) ∈ interior (K : Set _))
    (hP₀ : (0 : Space (m+1)) ∈ interior (P : Set _))
    (hAK : faceRefines A K) (hAP : faceRefines A P) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    bodyVolume (K+t • P) - bodyVolume (K+s • P) =
      ∫ r in s..t, ∑ u ∈ polytopeNormals A hA, h P u.val * bodyVolume (projectedFace (K+r • P) u) := by
  rw [facet_pencil_volume_increment_fixedNormals hA hK hP hK₀ hP₀ hAK hAP hs hst,
    intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul]
  · exact fun u _ ↦ (intervalIntegrable_projectedFace_pencil K P u hs hst).const_mul _

end AFEquality
