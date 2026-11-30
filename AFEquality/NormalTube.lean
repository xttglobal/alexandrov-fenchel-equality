/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FacetChart

/-! A finite localized surface-area bound derived from disjoint exterior
prisms of equal thickness. This is valid for every compact convex body. -/
noncomputable section
namespace AFEquality
open Set MeasureTheory
open scoped RealInnerProductSpace Pointwise
variable {m : ℕ}

theorem exposedFace_ball_singleton {n : ℕ} (u : Sphere n) :
    exposedFace (ballBody n) u.val = {u.val} := by
  have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  ext x
  constructor
  · intro hx
    have hn : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx.1
    have hi : ⟪u.val,x⟫ = 1 := hx.2.trans (h_unitBall u)
    have hd := norm_sub_sq_real u.val x
    rw [hi,hu] at hd
    have hz : ‖u.val-x‖ = 0 := by
      nlinarith [sq_nonneg ‖u.val-x‖,mul_nonneg (sub_nonneg.mpr hn)
        (show 0 ≤ 1+‖x‖ by positivity),norm_nonneg (u.val-x)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm
  · rintro rfl
    exact ⟨Metric.sphere_subset_closedBall u.property, by rw [real_inner_self_eq_norm_sq,hu,h_unitBall]; norm_num⟩

theorem projectedFace_ball_zero (u : Sphere (m+1)) : projectedFace (ballBody _) u = 0 := by
  apply SetLike.coe_injective
  rw [coe_projectedFace_eq_image_tangentCoordinates,exposedFace_ball_singleton,image_singleton]
  change {tangentCoordinates u u.val} = {(0 : Space m)}
  congr 1
  ext j
  simp [tangentCoordinates,normalCoordinates,rotateNormal_self]

private theorem mem_ball_sweep_iff (K : Body (m+1)) (u : Sphere (m+1)) {r s : ℝ} (hr : 0 < r)
    (z : Space (m+1)) : z ∈ sweptFace K (ballBody _) u r s ↔
      ∃ t ∈ Icc r s, ∃ x ∈ exposedFace K u.val, x+t • u.val = z := by
  constructor
  · rintro ⟨t,ht,hz⟩
    rw [exposedFace_add,exposedFace_smul_body _ _ (hr.trans_le ht.1),exposedFace_ball_singleton] at hz
    obtain ⟨x,hx,_,⟨y,hy,rfl⟩,he⟩ := hz
    obtain rfl : y = u.val := hy
    exact ⟨t,ht,x,hx,he⟩
  · rintro ⟨t,ht,x,hx,rfl⟩
    refine ⟨t,ht,?_⟩
    rw [exposedFace_add,exposedFace_smul_body _ _ (hr.trans_le ht.1),exposedFace_ball_singleton]
    exact add_mem_add hx (Set.smul_mem_smul_set (Set.mem_singleton u.val))

theorem volume_ball_sweep (K : Body (m+1)) (u : Sphere (m+1)) {r : ℝ} (hr : 0 < r) :
    volume.real (sweptFace K (ballBody _) u r (2*r)) = r * exposedFaceArea K u := by
  have hle : r ≤ 2*r := by linarith
  rw [volume_sweptFace _ _ _ hr hle (by simp), h_unitBall, one_mul]
  have he (t : ℝ) (ht : t ∈ uIcc r (2*r)) :
      bodyVolume (projectedFace (K+t • ballBody _) u) = exposedFaceArea K u := by
    rw [uIcc_of_le hle] at ht
    have hz : t • (0 : Body m) = 0 := by
      apply SetLike.coe_injective
      change t • ({0} : Set (Space m)) = {0}
      simp
    rw [projectedFace_add,projectedFace_smul _ _ (hr.trans_le ht.1),projectedFace_ball_zero,
      hz,add_zero,projectedFace_volume]
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const]
  change (2*r-r) * _ = _
  ring

private theorem ball_parallel_face_injective (K : Body (m+1)) :
    Function.Injective (fun u : Sphere (m+1) => exposedFace (K+ballBody _) u.val) := by
  intro u v he
  obtain ⟨x,hx⟩ := exposedFace_nonempty K u.val
  have hm : x+u.val ∈ exposedFace (K+ballBody _) u.val := by
    rw [exposedFace_add,exposedFace_ball_singleton]
    exact add_mem_add hx (Set.mem_singleton _)
  change exposedFace (K+ballBody _) u.val = exposedFace (K+ballBody _) v.val at he
  rw [he] at hm
  have hh := hm.2
  rw [inner_add_right,h_add,h_unitBall] at hh
  have hw := le_support K (innerSL ℝ v.val) hx.1
  change ⟪v.val,x⟫ ≤ h K v.val at hw
  have hu := mem_sphere_zero_iff_norm.mp u.property
  have hv := mem_sphere_zero_iff_norm.mp v.property
  have hd := norm_sub_sq_real v.val u.val
  rw [hu,hv] at hd
  apply Subtype.ext
  symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [sq_nonneg ‖v.val-u.val‖,norm_nonneg (v.val-u.val)]

/-- A finite union of balls of radius r covering the selected exposed faces
controls their total tangential area by a constant times r^(n−1) per ball. -/
theorem sum_exposedFaceArea_le_cover (K : Body (m+1)) (U : Finset (Sphere (m+1)))
    {b : ℕ} (centers : Fin b → Space (m+1)) {r : ℝ} (hr : 0 < r)
    (cover : ∀ u ∈ U, exposedFace K u.val ⊆ ⋃ i, Metric.closedBall (centers i) r) :
    r * (∑ u ∈ U, exposedFaceArea K u) ≤
      b * ((3*r)^(m+1) * volume.real (Metric.closedBall (0 : Space (m+1)) 1)) := by
  let T := fun u : Sphere (m+1) => sweptFace K (ballBody _) u r (2*r)
  have hC (u) : IsCompact (T u) := isCompact_sweptFace _ _ _ hr
  have hsum : volume.real (⋃ u ∈ U, T u) = ∑ u ∈ U, volume.real (T u) := by
    apply measureReal_biUnion_finset₀
    · intro u _ v _ huv
      exact aeDisjoint_sweptFaces _ _ hr (by simp) (by simp)
        (fun e => huv (ball_parallel_face_injective K e))
    · exact fun u _ => (hC u).measurableSet.nullMeasurableSet
    · exact fun u _ => (hC u).measure_lt_top.ne
  have hcov : (⋃ u ∈ U, T u) ⊆ ⋃ i, Metric.closedBall (centers i) (3*r) := by
    intro z hz
    obtain ⟨u,hu,hz⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨t,ht,x,hx,rfl⟩ := (mem_ball_sweep_iff K u hr z).mp hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (cover u hu hx)
    apply Set.mem_iUnion.mpr
    refine ⟨i,?_⟩
    have hnorm : ‖t • u.val‖ = t := by
      simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hr.le.trans ht.1),
        mem_sphere_zero_iff_norm.mp u.property]
    have hdist := dist_triangle (x+t • u.val) x (centers i)
    rw [dist_eq_norm (x+_ ) x,add_sub_cancel_left,hnorm] at hdist
    change dist x (centers i) ≤ r at hi
    change dist _ _ ≤ _
    linarith [ht.2]
  have hfin : IsCompact (⋃ i, Metric.closedBall (centers i) (3*r)) :=
    isCompact_iUnion fun i => isCompact_closedBall _ _
  have hle := (measureReal_mono (μ := volume) hcov hfin.measure_lt_top.ne).trans
    (measureReal_iUnion_fintype_le (μ := volume) (fun i => Metric.closedBall (centers i) (3*r)))
  rw [hsum] at hle
  simp only [T,volume_ball_sweep K _ hr,← Finset.mul_sum,Measure.addHaar_real_closedBall' volume _
    (by positivity : 0 ≤ 3*r),finrank_euclideanSpace,Fintype.card_fin,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at hle
  linarith only [hle]

end AFEquality
