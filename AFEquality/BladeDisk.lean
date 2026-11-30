/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.EquatorialSupports
import AFEquality.SegmentTraceContinuity
import AFEquality.CriticalSupportSpan

/-! A continuously moving Euclidean disk that isolates the two opposite
intrinsic normal directions of a blade. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped RealInnerProductSpace NNReal
variable {n : ℕ}

def flattenNormal (z : Sphere n) : Space n →ₗ[ℝ] Space n :=
  LinearMap.id - (innerSL ℝ z.val).toLinearMap.smulRight z.val

@[simp] theorem flattenNormal_apply (z : Sphere n) (x : Space n) :
    flattenNormal z x = x-⟪z.val,x⟫ • z.val := rfl

def bladeDisk (z : Sphere n) : Body n := linearImage (flattenNormal z) (ballBody n)

private theorem norm_unit (z : Sphere n) : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property

private theorem flatten_bound (z w : Sphere n) (x : Space n) (small : ‖x‖ ≤ 1) :
    dist (flattenNormal z x) (flattenNormal w x) ≤ 2*dist z w := by
  have eq : flattenNormal z x-flattenNormal w x =
      ⟪w.val-z.val,x⟫ • w.val + ⟪z.val,x⟫ • (w.val-z.val) := by
    rw [flattenNormal_apply,flattenNormal_apply,inner_sub_left,sub_smul,smul_sub]
    abel
  have a := abs_real_inner_le_norm (w.val-z.val) x
  have b := abs_real_inner_le_norm z.val x
  rw [norm_unit,one_mul] at b
  have la : |⟪w.val-z.val,x⟫| ≤ ‖w.val-z.val‖ := a.trans (mul_le_of_le_one_right (norm_nonneg _) small)
  have lb : |⟪z.val,x⟫| * ‖w.val-z.val‖ ≤ ‖w.val-z.val‖ := mul_le_of_le_one_left (norm_nonneg _) (b.trans small)
  rw [dist_eq_norm,eq]
  change _ ≤ 2*dist z.val w.val
  rw [dist_comm,dist_eq_norm]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,norm_unit,mul_one]
  linarith

theorem continuous_bladeDisk : Continuous (bladeDisk (n:=n)) := by
  apply LipschitzWith.continuous (K:=(2:ℝ≥0))
  apply LipschitzWith.of_dist_le_mul
  intro z w
  have near (u v : Sphere n) (x : Space n) (hx : x ∈ bladeDisk u) :
      ∃ y ∈ bladeDisk v, dist x y ≤ 2*dist u v := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨flattenNormal v y,⟨y,hy,rfl⟩,flatten_bound u v y (mem_closedBall_zero_iff.mp hy)⟩
  apply Metric.hausdorffDist_le_of_mem_dist (by positivity) (near z w)
  intro x hx
  obtain ⟨y,hy,d⟩ := near w z x hx
  exact ⟨y,hy,d.trans_eq (congrArg (2*·) (dist_comm w z))⟩

theorem disk_mem_orthogonal (z : Sphere n) {x} (hx : x ∈ bladeDisk z) : ⟪z.val,x⟫ = 0 := by
  obtain ⟨y,_,rfl⟩ := hx
  rw [flattenNormal_apply,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_unit]
  ring

theorem tangent_bladeDisk (z : Sphere (n+1)) : linearImage (tangentCoordinates z) (bladeDisk z) = ballBody n := by
  rw [← tangent_ball z]
  apply SetLike.coe_injective
  change (tangentCoordinates z) '' ((flattenNormal z) '' (ballBody (n+1) : Set (Space (n+1)))) = _
  rw [image_image]
  apply image_congr
  intro x _
  have k : tangentCoordinates z z.val = 0 := LinearMap.mem_ker.mp ((tangentCoordinates_ker z).symm ▸ Submodule.mem_span_singleton_self z.val)
  simp [k]

def oppositeRay (z : Sphere n) : Sphere n := ⟨-z.val,mem_sphere_zero_iff_norm.mpr (by rw [norm_neg,norm_unit])⟩

private theorem volume_zero_inside_proper (D : Fin (n+1) → Body (n+1)) (S : Submodule ℝ (Space (n+1)))
    (proper : S ≠ ⊤) (inside : ∀ j, (D j : Set (Space (n+1))) ⊆ S) : mixedVolume D = 0 := by
  have dim := Submodule.finrank_lt_finrank_of_lt ((lt_top_iff_ne_top).mpr proper)
  have le : collectionSpan D Finset.univ ≤ S := Finset.sup_le (fun j _ =>
    (AffineSubspace.direction_le (affineSpan_le_of_subset_coe (s₁:=S.toAffineSubspace) (inside j))).trans_eq S.toAffineSubspace_direction)
  have no : ¬ EssentialCollection D := by
    intro ess
    have rank := ess Finset.univ
    have upper := Submodule.finrank_mono le
    rw [Finset.card_univ,Fintype.card_fin,collectionRank] at rank
    simp only [finrank_top,finrank_euclideanSpace,Fintype.card_fin] at dim
    omega
  refine le_antisymm (le_of_not_gt (fun h => no ((mixedVolume_pos_iff_essentialCollection _).mp h))) ?_
  rw [← Fin.cons_self_tail D]
  exact mixedVolume_nonneg_of_area (mixedAreaMeasure_represents _) _

private theorem disk_support_in_line (z : Sphere (n+1)) (w : Sphere (n+1))
    (mem : w ∈ (mixedAreaMeasure (fun _ : Fin n => bladeDisk z)).toMeasure.support) : w.val ∈ ℝ ∙ z.val := by
  let S := (ℝ ∙ z.val)ᗮ
  let A := fun _ : Fin n => bladeDisk z
  let μ := (mixedAreaMeasure A).toMeasure
  have norm := norm_unit z
  have z0 : z.val ≠ 0 := fun e => by simp [e] at norm
  have notTop : S ≠ ⊤ := by
    intro t
    have inside : z.val ∈ S := t ▸ trivial
    have eq : ⟪z.val,z.val⟫ = 0 := Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self _) inside
    exact z0 (inner_self_eq_zero.mp eq)
  have neg (v : Space (n+1)) (hv : v ∈ S) : ⟪w.val,v⟫ ≤ 0 := by
    let K := segmentBody 0 v
    have contained : (K : Set (Space (n+1))) ⊆ S := S.convex.segment_subset (S.zero_mem) hv
    let F : Fin (n+1) → Body (n+1) := Fin.cons K A
    have hi : ∀ j : Fin (n+1), (F j : Set (Space (n+1))) ⊆ S := by
      intro j
      exact Fin.cases contained (fun _ x hx => Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (disk_mem_orthogonal z hx)) j
    have zero := volume_zero_inside_proper (Fin.cons K A) S notTop hi
    have int := (mixedAreaMeasure_represents A).2 K
    rw [zero,mul_zero] at int
    have nonnegative (u : Sphere (n+1)) : 0 ≤ sphereSupport K u := by
      change 0 ≤ support K (innerSL ℝ u.val)
      simpa using le_support K (innerSL ℝ u.val) (left_mem_segment ℝ (0:Space (n+1)) v)
    have integrable := (sphereSupport K).continuous.integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace _)
    have ae := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall nonnegative) integrable).mp int
    have val : sphereSupport K w = 0 := Measure.support_subset_of_isClosed (isClosed_eq (sphereSupport K).continuous continuous_const) ae mem
    exact (le_support K (innerSL ℝ w.val) (right_mem_segment ..)).trans_eq val
  have orth : w.val ∈ Sᗮ := by
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro x hx
    have a := neg x hx
    have b := neg (-x) (S.neg_mem hx)
    rw [inner_neg_right] at b
    exact le_antisymm a (neg_nonpos.mp b)
  simpa only [S,Submodule.orthogonal_orthogonal] using orth

theorem disk_support_poles (z : Sphere (n+1)) :
    (mixedAreaMeasure (fun _ : Fin n => bladeDisk z)).toMeasure.support ⊆ {z,oppositeRay z} := by
  intro w hw
  obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp (disk_support_in_line z w hw)
  have unit := congrArg norm e
  rw [norm_smul,Real.norm_eq_abs,norm_unit,norm_unit,mul_one] at unit
  rcases abs_eq_abs.mp (unit.trans (abs_one (α:=ℝ)).symm) with p|p
  · left
    exact Subtype.ext (by simpa [p] using e.symm)
  · right
    exact Subtype.ext (by simpa [p,oppositeRay] using e.symm)

theorem positive_disk_segment (z : Sphere (n+1)) :
    0 < mixedVolume (Fin.cons (segmentBody 0 z.val) (fun _ : Fin n => bladeDisk z)) := by
  have id := mixedVolume_unitSegment z (fun _ : Fin n => bladeDisk z)
  simp_rw [tangent_bladeDisk] at id
  rw [mixedVolume_self] at id
  have vol : 0 < bodyVolume (ballBody n) := ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior volume ⟨0,(Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall)
      (Metric.mem_ball_self zero_lt_one)⟩).ne' (ballBody n).isCompact.measure_ne_top
  exact pos_of_mul_pos_right (id ▸ vol) (by positivity)

end AFEquality.SubspaceProduct
