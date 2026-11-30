/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolytopeFormula

/-! Orthonormal normal and tangential coordinates for an exposed face. -/

noncomputable section
namespace AFEquality

open Set
open scoped RealInnerProductSpace
variable {m : ℕ}

/-- The Householder reflection sending the unit normal to the first coordinate. -/
def rotateNormal (u : Sphere (m+1)) : Space (m+1) ≃ₗᵢ[ℝ] Space (m+1) :=
  Submodule.reflection (ℝ ∙ (u.val - EuclideanSpace.single 0 (1 : ℝ)))ᗮ

theorem rotateNormal_self (u : Sphere (m+1)) :
    rotateNormal u u.val = EuclideanSpace.single 0 (1 : ℝ) := by
  apply Submodule.reflection_sub
  simp

/-- The first coordinate measures height in the chosen normal and the remaining
coordinates form an orthonormal chart on its orthogonal complement. -/
def normalCoordinates (u : Sphere (m+1)) : Space (m+1) →ₗ[ℝ] (ℝ × Space m) where
  toFun x := ((rotateNormal u x) 0,
    WithLp.toLp 2 (fun j ↦ (rotateNormal u x) ((0 : Fin (m+1)).succAbove j)))
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

theorem normalCoordinates_fst (u : Sphere (m+1)) (x : Space (m+1)) :
    (normalCoordinates u x).1 = ⟪u.val,x⟫ := by
  rw [← (rotateNormal u).inner_map_map u.val x, rotateNormal_self, EuclideanSpace.inner_single_left]
  simp [normalCoordinates]

def tangentCoordinates (u : Sphere (m+1)) : Space (m+1) →ₗ[ℝ] Space m :=
  (LinearMap.snd ℝ ℝ (Space m)).comp (normalCoordinates u)

theorem coe_projectedFace_eq_image_tangentCoordinates (K : Body (m+1)) (u : Sphere (m+1)) :
    (projectedFace K u : Set (Space m)) = tangentCoordinates u '' exposedFace K u.val := rfl

/-- The Euclidean inner product in the tangential chart is the ambient inner
product with the product of the two normal coordinates removed. -/
theorem tangentCoordinates_inner (u : Sphere (m+1)) (v x : Space (m+1)) :
    ⟪tangentCoordinates u v,tangentCoordinates u x⟫ = ⟪v,x⟫ - ⟪u.val,v⟫ * ⟪u.val,x⟫ := by
  have split : ⟪rotateNormal u v,rotateNormal u x⟫ =
      (normalCoordinates u v).1 * (normalCoordinates u x).1 +
        ⟪tangentCoordinates u v,tangentCoordinates u x⟫ := by
    rw [PiLp.inner_apply, Fin.sum_univ_succAbove _ (0 : Fin (m+1)),PiLp.inner_apply]
    change ⟪(rotateNormal u v) 0,(rotateNormal u x) 0⟫ +
      (∑ j : Fin m, ⟪(rotateNormal u v) ((0 : Fin (m+1)).succAbove j),
        (rotateNormal u x) ((0 : Fin (m+1)).succAbove j)⟫) = _
    rw [Real.inner_apply ((rotateNormal u v) 0) ((rotateNormal u x) 0)]
    rfl
  rw [(rotateNormal u).inner_map_map,normalCoordinates_fst,normalCoordinates_fst] at split
  linarith

end AFEquality
