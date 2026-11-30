/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MixedHessianFlux
import AFEquality.WallEdgeTensor
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Locality of weak column divergence for the signed measure tensors on a wall. -/

noncomputable section
namespace AFEquality.WallStress
open Set MeasureTheory
open scoped ContDiff Manifold
open Extrusion.MixedChartWindow

/-- A test of compact support splits into finitely many tests supported in
the neighborhoods where the columns have zero divergence. -/
theorem columnDivergenceFree_of_locally {n : ℕ} {D : Set (Space n)}
    {T : Space n → Space n → SignedMeasure (Space n)}
    (patch : ∀ x ∈ D, ∃ U : Set (Space n), IsOpen U ∧ x ∈ U ∧ ColumnDivergenceFree U T) :
    ColumnDivergenceFree D T := by
  classical
  intro f smooth compact support b
  choose U op point div using fun z : D => patch z z.property
  have cover : tsupport f ⊆ ⋃ z : D, U z :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,support hx⟩,point _⟩
  obtain ⟨J,subcover⟩ := compact.elim_finite_subcover U op cover
  have finiteCover : tsupport f ⊆ ⋃ j : J, U j.val := by
    intro x hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp (subcover hx)
    obtain ⟨j,h⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨⟨z,j⟩,h⟩
  obtain ⟨ρ,sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ,Space n))
    (isClosed_tsupport f) (fun j : J => U j.val) (fun j => op j.val) finiteCover
  let g (j : J) (x : Space n) := ρ j x * f x
  have dg (j : J) : ContDiff ℝ 1 (g j) :=
    (((ρ j).contMDiff.contDiff).of_le (by simp)).mul smooth
  have cg (j : J) : HasCompactSupport (g j) := compact.mul_left
  have sg (j : J) : tsupport (g j) ⊆ U j.val := tsupport_mul_subset_left.trans (sub j)
  have reconstruct : f = fun y => ∑ j, g j y := by
    funext y
    by_cases zero : f y = 0
    · simp [g,zero]
    have mem := subset_tsupport f (show y ∈ Function.support f from zero)
    have total := ρ.sum_eq_one mem
    rw [finsum_eq_sum_of_fintype] at total
    simp only [g,← Finset.sum_mul,total,one_mul]
  let axis (a : Fin n) : Space n := EuclideanSpace.single a 1
  have grad (a : Fin n) (x : Space n) :
      fderiv ℝ f x (axis a) = ∑ j, fderiv ℝ (g j) x (axis a) := by
    conv_lhs => rw [reconstruct]
    rw [fderiv_fun_sum (fun j _ => ((dg j).differentiable (by decide)) x)]
    simp
  have weights (a : Fin n) (j : J) :
      (T (axis a) (axis b)).Integrable (fun x => fderiv ℝ (g j) x (axis a)) := by
    letI := WallEdge.variation_finite (T (axis a) (axis b))
    exact (((dg j).continuous_fderiv (by decide)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((cg j).fderiv_apply ℝ _)
  change (∑ a, ∫ᵛ x, fderiv ℝ f x (axis a) ∂•(T (axis a) (axis b))) = 0
  simp_rw [grad]
  simp_rw [VectorMeasure.integral_finsetSum Finset.univ (fun j _ => weights _ j)]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => div j.val (g j) (dg j) (cg j) (sg j) b

end AFEquality.WallStress
