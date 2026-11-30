/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MixedHessianFlux
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-! A positive divergence-free stress carried by a compact wall inside the chart vanishes. -/

noncomputable section
namespace AFEquality.WallStress

open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold

variable {n : ℕ}

abbrev axis (j : Fin n) : Space n := EuclideanSpace.single j (1:ℝ)

open Extrusion.MixedChartWindow

/-- Localize a linear functional without changing its derivative on the compact set. -/
theorem compact_linear_test {Ω K : Set (Space n)} (ho : IsOpen Ω) (hc : IsCompact K)
    (inside : K ⊆ Ω) (l : Space n →L[ℝ] ℝ) :
    ∃ f : Space n → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω ∧
      ∀ x ∈ K, fderiv ℝ f x = l := by
  obtain ⟨L,hL,neigh,sub⟩ := exists_compact_between hc ho inside
  obtain ⟨χ,oneNear,vanish,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ, Space n)) (n:=⊤) hc.isClosed neigh
  let f : Space n → ℝ := fun x => χ x * l x
  have supp : tsupport f ⊆ L := by
    apply closure_minimal _ hL.isClosed
    intro x hx
    by_contra outside
    exact hx (show f x = 0 by simp [f,vanish x outside])
  refine ⟨f,χ.contMDiff.contDiff.mul l.contDiff,
    hL.of_isClosed_subset (isClosed_tsupport _) supp,supp.trans sub,?_⟩
  intro x hx
  have eq : f =ᶠ[𝓝 x] l := (eventually_nhdsSet_iff_forall.mp oneNear x hx).mono
    (fun y hy => by simp [f,hy])
  exact eq.fderiv_eq.trans l.fderiv

/-- A coordinate test isolates the entire mass of the selected diagonal entry. -/
theorem diagonal_mass_zero {Ω K : Set (Space n)} (ho : IsOpen Ω) (hc : IsCompact K)
    (inside : K ⊆ Ω) (T : Space n → Space n → SignedMeasure (Space n))
    (div : ColumnDivergenceFree Ω (cutTensor T K)) (a : Fin n)
    [IsFiniteMeasure (T (axis a) (axis a)).variation] : T (axis a) (axis a) K = 0 := by
  classical
  let l : Space n →L[ℝ] ℝ := EuclideanSpace.proj a
  obtain ⟨f,hf,hcpt,supp,der⟩ := compact_linear_test ho hc inside l
  have row := div f (hf.of_le (by simp)) hcpt supp a
  change (∑ j, ∫ᵛ x in K, fderiv ℝ f x (axis j) ∂•(T (axis j) (axis a))) = 0 at row
  have coord (j : Fin n) : l (axis j) = if a = j then 1 else 0 := by
    change (EuclideanSpace.single j (1:ℝ)) a = _
    simp
  have reduce (j : Fin n) :
      (∫ᵛ x in K, fderiv ℝ f x (axis j) ∂•(T (axis j) (axis a))) =
        ∫ᵛ _ in K, (if a = j then (1:ℝ) else 0) ∂•(T (axis j) (axis a)) := by
    apply VectorMeasure.integral_congr_ae
    rw [VectorMeasure.variation_restrict hc.measurableSet]
    filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
    rw [der x hx,coord]
  simp_rw [reduce] at row
  rw [Finset.sum_eq_single a] at row
  · simpa [VectorMeasure.restrict_apply _ hc.measurableSet MeasurableSet.univ] using row
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- In a chart the cofactor entries are the mixed Hessian of the original
convex entries. A divergence-free restriction to a compact interior wall is zero. -/
theorem compact_mixedHessian_zero {m : ℕ} (W : Extrusion.MixedChartWindow (m+1))
    (i : Fin (m+2)) (B : Fin m → W.Entry) {Ω K : Set (Space (m+1))}
    (ho : IsOpen Ω) (hc : IsCompact K) (inside : K ⊆ Ω)
    (div : ColumnDivergenceFree Ω (cutTensor (fun v w => W.mixedHessianTensor i B v w) K)) :
    ∀ a b : Fin (m+1), (W.mixedHessianTensor i B (axis a) (axis b)).restrict K = 0 := by
  have diag (a : Fin (m+1)) : W.mixedHessianTensor i B (axis a) (axis a) K = 0 := by
    let T := fun v w : Space (m+1) => W.mixedHessianTensor i B v w
    have diagEq : T (axis a) (axis a) = (W.mass i (Fin.cons (W.rankOneQuadratic (axis a)) B)).toSignedMeasure :=
      W.mixedHessianTensor_diagonal i B (axis a)
    haveI : IsFiniteMeasure (T (axis a) (axis a)).variation := by
      rw [diagEq,Measure.variation_toSignedMeasure]
      infer_instance
    exact diagonal_mass_zero ho hc inside T div a
  have small (a : Fin (m+1)) {A : Set (Space (m+1))} (ms : MeasurableSet A) (sub : A ⊆ K) :
      W.mixedHessianTensor i B (axis a) (axis a) A = 0 := by
    have full := diag a
    rw [W.mixedHessianTensor_diagonal,Measure.toSignedMeasure_apply_measurable hc.measurableSet] at full
    rw [W.mixedHessianTensor_diagonal,Measure.toSignedMeasure_apply_measurable ms]
    exact le_antisymm ((measureReal_mono sub).trans full.le) ENNReal.toReal_nonneg
  intro a b
  ext A ms
  rw [VectorMeasure.restrict_apply _ hc.measurableSet ms,_root_.zero_apply]
  have ab := W.mixedHessianTensor_abs_le i B (axis a) (axis b) (ms.inter hc.measurableSet)
  rw [small a (ms.inter hc.measurableSet) inter_subset_right,
    small b (ms.inter hc.measurableSet) inter_subset_right] at ab
  exact abs_nonpos_iff.mp (by linarith only [ab])

end AFEquality.WallStress
