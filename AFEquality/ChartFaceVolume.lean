/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FacetWeightsAll
import AFEquality.SegmentMeasure

/-! The projected-volume factor in the lower hemisphere chart. A sweep of a
single face by translation computes its volume in both coordinate systems. -/

noncomputable section
namespace AFEquality.Extrusion
open Set MeasureTheory
open scoped RealInnerProductSpace NNReal Pointwise

variable {n : ℕ}

def exposedBody (K : Body (n+1)) (u : Sphere (n+1)) : Body (n+1) :=
  ⟨exposedFace K u.val,(isExposed_exposedFace K u.val).convex K.convex,
    (isExposed_exposedFace K u.val).isCompact K.isCompact,exposedFace_nonempty K u.val⟩

private theorem smul_pointBody {m : ℕ} (a : ℝ) (v : Space m) : a • pointBody v = pointBody (a • v) := by
  apply SetLike.coe_injective
  change a • ({v} : Set _) = {a • v}
  exact Set.image_singleton

private theorem exposedFace_pointBody {m : ℕ} (v u : Space m) : exposedFace (pointBody v) u = {v} := by
  ext z
  change (z ∈ ({v} : Set _) ∧ ⟪u,z⟫ = h (pointBody v) u) ↔ z ∈ ({v} : Set _)
  simp only [mem_singleton_iff,h_point]
  exact ⟨And.left,fun e => ⟨e,e ▸ rfl⟩⟩

private theorem swept_vertical_segment (i : Fin (n+1)) (K : Body (n+1)) (u : Sphere (n+1)) (r : ℝ≥0) :
    let e := PiLp.single 2 i (1 : ℝ)
    sweptFace K (pointBody (-e)) u 1 (1+r) =
      ((exposedBody K u + axisSegment i r + pointBody (-((1+(r:ℝ)) • e)) : Body (n+1)) : Set _) := by
  dsimp only
  let e : Space (n+1) := PiLp.single 2 i 1
  ext z
  constructor
  · rintro ⟨t,ht,hz⟩
    rw [smul_pointBody,exposedFace_add,exposedFace_pointBody] at hz
    obtain ⟨a,ha,_,he,rfl⟩ := hz
    rw [show _ = t • (-e) from he]
    let b := 1+(r:ℝ)-t
    have hb : b ∈ Icc 0 (r:ℝ) := ⟨sub_nonneg.mpr ht.2,by dsimp [b]; linarith [ht.1]⟩
    refine ⟨a+b • e,⟨a,ha,b • e,⟨b,hb,rfl⟩,rfl⟩,-((1+(r:ℝ)) • e),rfl,?_⟩
    dsimp [b]
    module
  · rintro ⟨_,⟨a,ha,b,⟨t,ht,rfl⟩,rfl⟩,v,hv,rfl⟩
    have ev : v = -((1+(r:ℝ)) • e) := hv
    let s := 1+(r:ℝ)-t
    have hs : s ∈ Icc (1:ℝ) (1+(r:ℝ)) := by
      dsimp [s]
      exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
    refine ⟨s,hs,?_⟩
    rw [smul_pointBody,exposedFace_add,exposedFace_pointBody]
    refine ⟨a,ha,s • (-e),rfl,?_⟩
    change a+s • (-e) = a+t • e+v
    rw [ev]
    dsimp [s]
    module

/-- Orthogonal projection onto the coordinate hyperplane multiplies the intrinsic
volume of an exposed face by the absolute coordinate of its unit normal. The
normal here belongs to the lower hemisphere. -/
theorem horizontal_face_volume (i : Fin (n+1)) (K : Body (n+1)) (u : Sphere (n+1))
    (hu : u.val i < 0) :
    volume.real (dropCoordinate i '' exposedFace K u.val) =
      (-u.val i) * bodyVolume (projectedFace K u) := by
  let e : Space (n+1) := PiLp.single 2 i 1
  let P := pointBody (-e)
  let F := exposedBody K u
  have he : h P u.val = -u.val i := by simp [P,e,EuclideanSpace.inner_single_right]
  have trans (t : ℝ) : bodyVolume (projectedFace (K+t • P) u) = bodyVolume (projectedFace K u) := by
    rw [show t • P = pointBody (t • (-e)) from smul_pointBody ..,projectedFace_add,
      projectedFace_pointBody,bodyVolume_add_point]
  have eq (r : ℝ≥0) : bodyVolume F+(r:ℝ)*bodyVolume (project i F) =
      (-u.val i)*((r:ℝ)*bodyVolume (projectedFace K u)) := by
    have h := volume_sweptFace K P u (s := 1) (t := 1+(r:ℝ)) zero_lt_one
      (by linarith [r.coe_nonneg]) (he.symm ▸ neg_pos.mpr hu)
    simp_rw [trans] at h
    rw [intervalIntegral.integral_const,he,swept_vertical_segment] at h
    change bodyVolume (F + axisSegment i r + pointBody _) = _ at h
    rw [bodyVolume_add_point,bodyVolume_add_axisSegment] at h
    simpa only [add_sub_cancel_left,smul_eq_mul] using h
  have h₀ := eq 0
  have h₁ := eq 1
  simp only [NNReal.coe_zero,NNReal.coe_one,zero_mul,mul_zero,add_zero,one_mul] at h₀ h₁
  change bodyVolume (project i F) = _
  linarith

end AFEquality.Extrusion
