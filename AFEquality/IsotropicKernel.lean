/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SignedFacetComparison
import AFEquality.FacetKernelEndpoints

/-! Two orthogonal null vectors in the Alexandrov form are proportional
modulo the mixed-area kernel, even for a lightlike comparison body. -/

noncomputable section
namespace AFEquality
open FacetMatrix.SimpleFacetChart
variable {m : ℕ}

private theorem null_ordered_proportional (C : Fin m → Body (m+2)) (X Y H R : Body (m+2))
    (rr : 0 < afVolume R R C) (hr : 0 < afVolume H R C)
    (prim : afVolume X H C = afVolume Y H C)
    (quad : afVolume X X C - 2*afVolume X Y C + afVolume Y Y C = 0)
    (ord : afVolume Y R C ≤ afVolume X R C) :
    ∃ a : ℝ, ∀ T, afVolume T X C-afVolume T Y C = a*afVolume T H C := by
  let a := (afVolume X R C-afVolume Y R C)/afVolume H R C
  have pos : 0 ≤ a := div_nonneg (sub_nonneg.mpr ord) hr.le
  let Z := Y+a • H
  have form (T : Body (m+2)) : afVolume Z T C = afVolume Y T C+a*afVolume H T C :=
    afVolume_perturb (mixedAreaMeasure_represents _) Y H pos
  have right (T : Body (m+2)) : afVolume T Z C = afVolume T Y C+a*afVolume T H C := by
    rw [afVolume_comm T Z,form,afVolume_comm Y T,afVolume_comm H T]
  have pr : afVolume X R C = afVolume Z R C := by
    rw [form]
    dsimp only [a]
    field_simp [hr.ne']
    ring
  have reduced : afVolume X X C - 2*afVolume X Z C + afVolume Z Z C = a^2*afVolume H H C := by
    rw [right X,form Z,right Y,right H,afVolume_comm H Y,prim]
    linear_combination quad
  have ker := primitive_signed_form_and_kernel C X Z R rr pr
  have nonneg : 0 ≤ a^2*afVolume H H C :=
    mul_nonneg (sq_nonneg _) (afVolume_nonneg_of_measure (mixedAreaMeasure_represents _) H)
  have zero := ker.2.mp (le_antisymm ker.1 (reduced ▸ nonneg))
  refine ⟨a,fun T => ?_⟩
  have t := (area_eq_iff_pairings X Z C).mp zero T
  rw [right] at t
  linarith only [t]

/-- The lightlike form of the signed equality criterion. Only the cross
pairing of H with a positive comparison R is required. -/
theorem signed_null_proportional (C : Fin m → Body (m+2)) (X Y H R : Body (m+2))
    (rr : 0 < afVolume R R C) (hr : 0 < afVolume H R C)
    (prim : afVolume X H C = afVolume Y H C)
    (quad : afVolume X X C - 2*afVolume X Y C + afVolume Y Y C = 0) :
    ∃ a : ℝ, ∀ T, afVolume T X C-afVolume T Y C = a*afVolume T H C := by
  rcases le_total (afVolume Y R C) (afVolume X R C) with order|order
  · exact null_ordered_proportional C X Y H R rr hr prim quad order
  · have rev : afVolume Y Y C - 2*afVolume Y X C + afVolume X X C = 0 := by
      rw [afVolume_comm Y X]
      linarith only [quad]
    obtain ⟨a,val⟩ := null_ordered_proportional C Y X H R rr hr prim.symm rev order
    exact ⟨-a,fun T => by rw [neg_mul,← val T,neg_sub]⟩

end AFEquality
