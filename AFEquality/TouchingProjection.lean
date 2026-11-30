/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BallDirections
import AFEquality.SegmentMeasure
import Mathlib.Geometry.Convex.Cone.Face.Basic
import Mathlib.Tactic.Module

/-! The least face of a normal cone and restriction to a coordinate hyperplane. -/

noncomputable section

namespace AFEquality

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

private def faceAt (D : PointedCone ℝ E) (u : E) : PointedCone ℝ E where
  carrier := {w | w ∈ D ∧ ∃ t : ℝ, 0 ≤ t ∧ t • u-w ∈ D}
  zero_mem' := ⟨D.zero_mem,0,le_rfl,by simp⟩
  add_mem' := by
    rintro x y ⟨hx,t,ht,hx'⟩ ⟨hy,s,hs,hy'⟩
    refine ⟨D.add_mem hx hy,t+s,add_nonneg ht hs,?_⟩
    convert D.add_mem hx' hy' using 1
    module
  smul_mem' := by
    rintro ⟨c,hc⟩ x ⟨hx,t,ht,hx'⟩
    refine ⟨D.smul_mem hc hx,c*t,mul_nonneg hc ht,?_⟩
    change (c*t) • u-c • x ∈ D
    rw [← smul_smul, ← smul_sub]
    exact D.smul_mem hc hx'

private theorem faceAt_isFace (D : PointedCone ℝ E) (u : E) : (faceAt D u).IsFaceOf D := by
  apply PointedCone.IsFaceOf.of_mem_of_add_mem_left (F := faceAt D u) (C := D) (fun _ h => h.1)
  rintro x y hx hy ⟨_,t,ht,hxy⟩
  refine ⟨hx,t,ht,?_⟩
  convert D.add_mem hxy hy using 1
  abel

private theorem faceAt_subset {D : PointedCone ℝ E} {u : E} (hu : u ∈ D)
    {F : Set E} (hF : IsExtreme ℝ (D : Set E) F) (huF : u ∈ F) : (faceAt D u : Set E) ⊆ F := by
  rintro w ⟨hw,t,ht,hw'⟩
  let s := t+1
  have hs : 0 < s := by dsimp [s]; linarith
  have hs' : 0 < 1+s := by positivity
  let y := s⁻¹ • ((1+s) • u-w)
  have hy : y ∈ D := by
    apply D.smul_mem (inv_nonneg.mpr hs.le)
    have hh := D.add_mem hw' (D.smul_mem (by norm_num : (0:ℝ) ≤ 2) hu)
    convert hh using 1
    dsimp only [s]
    module
  apply hF.left_mem_of_mem_openSegment hw hy huF
  apply mem_openSegment_iff_div.mpr
  refine ⟨1,s,zero_lt_one,hs,?_⟩
  dsimp only [y]
  rw [smul_smul, show s/(1+s)*s⁻¹ = 1/(1+s) by field_simp, ← smul_add]
  rw [add_sub_cancel,smul_smul,one_div,inv_mul_cancel₀ hs'.ne',one_smul]

def normalPointed (K : Body n) (u : Space n) : PointedCone ℝ (Space n) :=
  PointedCone.ofConeComb (faceNormalCone K u) ⟨u,Subset.rfl⟩ (by
    intro w hw z hz a ha b hb
    rw [mem_faceNormalCone_iff] at hw hz ⊢
    intro x hx y hy
    simp only [inner_add_left,real_inner_smul_left]
    exact add_le_add (mul_le_mul_of_nonneg_left (hw x hx y hy) ha)
      (mul_le_mul_of_nonneg_left (hz x hx y hy) hb))

/-- A direction is in the touching cone precisely when it and the remainder
of some nonnegative multiple of the exposing direction lie in the normal cone. -/
theorem mem_touchingCone_iff (K : Body n) (u w : Space n) :
    w ∈ touchingCone K u ↔ w ∈ faceNormalCone K u ∧
      ∃ t : ℝ, 0 ≤ t ∧ t • u - w ∈ faceNormalCone K u := by
  let D := normalPointed K u
  have hu : u ∈ D := (Subset.rfl : exposedFace K u ⊆ exposedFace K u)
  have hF := faceAt_isFace D u
  have hf : u ∈ faceAt D u := ⟨hu,1,zero_le_one,by simp⟩
  change w ∈ touchingCone K u ↔ w ∈ faceAt D u
  exact ⟨fun h => h _ ⟨(faceAt D u).convex,hF.isExtreme,hf⟩,
    fun h _ hA => faceAt_subset hu hA.2.1 hA.2.2 h⟩

namespace Extrusion

theorem h_project (i : Fin (n+1)) (K : Body (n+1)) (u : Space n) :
    h (project i K) u = h K (insertZero i u) := by
  change sSup ((innerSL ℝ u) '' (dropCoordinate i '' (K : Set _))) = _
  rw [image_image]
  exact congrArg sSup (image_congr fun x _ => (inner_insertZero i u x).symm)

theorem exposedFace_project (i : Fin (n+1)) (K : Body (n+1)) (u : Space n) :
    exposedFace (project i K) u = dropCoordinate i '' exposedFace K (insertZero i u) := by
  ext p
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,he⟩
    exact ⟨x,⟨hx,by rwa [inner_insertZero,← h_project]⟩,rfl⟩
  · rintro ⟨x,⟨hx,he⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,by rwa [h_project,← inner_insertZero]⟩

theorem normalCone_project (i : Fin (n+1)) (K : Body (n+1)) (u w : Space n) :
    w ∈ faceNormalCone (project i K) u ↔ insertZero i w ∈ faceNormalCone K (insertZero i u) := by
  constructor
  · intro hw x hx
    have hx' : dropCoordinate i x ∈ exposedFace (project i K) u := by
      rw [exposedFace_project]
      exact mem_image_of_mem _ hx
    have he := (hw hx').2
    exact ⟨hx.1,by rwa [inner_insertZero, ← h_project]⟩
  · intro hw x hx
    rw [exposedFace_project] at hx ⊢
    exact image_mono hw hx

theorem touchingCone_project (i : Fin (n+1)) (K : Body (n+1)) (u : Space n) :
    touchingCone (project i K) u = insertZero i ⁻¹' touchingCone K (insertZero i u) := by
  ext w
  simp only [mem_preimage,mem_touchingCone_iff,normalCone_project,map_sub,map_smul]

end Extrusion
end AFEquality
