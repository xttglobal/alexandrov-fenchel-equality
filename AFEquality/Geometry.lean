/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Support
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Topology.Order.Compact

/-! Euclidean support functions, exposed faces and touching cones. -/

noncomputable section

namespace AFEquality

open Set
open scoped RealInnerProductSpace Pointwise

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Body (n : ℕ) := ConvexBody (Space n)
abbrev Sphere (n : ℕ) := Metric.sphere (0 : Space n) 1

variable {n : ℕ}

def pointBody (x : Space n) : Body n :=
  ⟨{x}, convex_singleton _, isCompact_singleton, singleton_nonempty _⟩

def ballBody (n : ℕ) : Body n :=
  ⟨Metric.closedBall 0 1, convex_closedBall _ _, isCompact_closedBall _ _,
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩

def h (K : Body n) (u : Space n) : ℝ := support K (innerSL ℝ u)

theorem continuous_h (K : Body n) : Continuous (h K) :=
  K.isCompact.continuous_sSup (f := fun u x => ⟪u, x⟫) continuous_inner

def sphereSupport (K : Body n) : C(Sphere n, ℝ) :=
  ⟨fun u => h K u, (continuous_h K).comp continuous_subtype_val⟩

@[simp] theorem h_add (K L : Body n) (u : Space n) :
    h (K + L) u = h K u + h L u := support_add ..

@[simp] theorem h_point (x u : Space n) : h (pointBody x) u = ⟪u, x⟫ := by
  simp [h, support, pointBody, innerSL_apply_apply]

@[simp] theorem h_zero (u : Space n) : h (0 : Body n) u = 0 := by
  change h (pointBody 0) u = 0
  simp

theorem h_smul {a : ℝ} (ha : 0 ≤ a) (K : Body n) (u : Space n) :
    h (a • K) u = a * h K u := by
  let l := innerSL ℝ u
  apply le_antisymm
  · apply (support_le _ _).2
    rintro _ ⟨x, hx, rfl⟩
    simpa [h, l] using mul_le_mul_of_nonneg_left (le_support K l hx) ha
  · obtain ⟨x, hx, he⟩ := support_attained K l
    simpa [h, l, map_smul, ← he] using le_support (a • K) l (Set.smul_mem_smul_set hx)

@[simp] theorem h_unitBall (u : Sphere n) : h (ballBody n) u = 1 := by
  have hu : ‖(u : Space n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  apply le_antisymm
  · apply (support_le _ _).2
    intro x hx
    have hx' : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    simpa [hu] using (real_inner_le_norm (u : Space n) x).trans
      (mul_le_mul_of_nonneg_left hx' (norm_nonneg _))
  · simpa [h, innerSL_apply_apply, real_inner_self_eq_norm_sq, hu] using
      (le_support (ballBody n) (innerSL ℝ (u : Space n))
        (show (u : Space n) ∈ ballBody n from Metric.sphere_subset_closedBall u.property))

theorem sphereSupport_eqOn_closure {K L : Body n} {s : Set (Sphere n)} :
    EqOn (sphereSupport K) (sphereSupport L) (closure s) ↔
      EqOn (sphereSupport K) (sphereSupport L) s :=
  ⟨fun hKL => hKL.mono subset_closure,
    fun hKL => hKL.closure (sphereSupport K).continuous (sphereSupport L).continuous⟩

def exposedFace (K : Body n) (u : Space n) : Set (Space n) :=
  {x | x ∈ K ∧ ⟪u, x⟫ = h K u}

theorem exposedFace_nonempty (K : Body n) (u : Space n) : (exposedFace K u).Nonempty := by
  obtain ⟨x, hx, hmax⟩ := support_attained K (innerSL ℝ u)
  exact ⟨x, hx, hmax⟩

/-- The normal cone at the exposed face consists of directions maximized on the whole face. -/
def faceNormalCone (K : Body n) (u : Space n) : Set (Space n) :=
  {w | exposedFace K u ⊆ exposedFace K w}

/-- The least convex face of the normal cone containing the direction. -/
def touchingCone (K : Body n) (u : Space n) : Set (Space n) :=
  ⋂₀ {F | Convex ℝ F ∧ IsExtreme ℝ (faceNormalCone K u) F ∧ u ∈ F}

theorem mem_touchingCone (K : Body n) (u : Space n) : u ∈ touchingCone K u :=
  fun _ hF => hF.2.2

/-- The dimension condition defining `Ext` in §1 of the paper, imposed on every
nonempty subfamily. -/
def extremeDirections {m : ℕ} (C : Fin m → Body n) : Set (Sphere n) :=
  {u | ∀ I : Finset (Fin m), I.Nonempty →
    I.card ≤ Module.finrank ℝ (Submodule.span ℝ (touchingCone (∑ i ∈ I, C i) u))ᗮ}

end AFEquality
