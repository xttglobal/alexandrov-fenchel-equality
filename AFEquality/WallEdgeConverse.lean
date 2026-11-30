/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallEdgeCut
import AFEquality.WallEdgeSeam
import AFEquality.CanonicalTensorDivergence

/-! The C¹ column-divergence conclusions for both half-planes and their seam. -/

noncomputable section
namespace AFEquality.WallEdge
open Set Filter MeasureTheory
open Extrusion Extrusion.MixedChartWindow
open scoped Topology ContDiff

/-- Subtraction of nested Borel cuts preserves the chart's C¹ column equation. -/
theorem column_cut_sdiff {k : ℕ} (T : Space k → Space k → SignedMeasure (Space k))
    {O A B : Set (Space k)} (ma : MeasurableSet A) (mb : MeasurableSet B) (inc : B ⊆ A)
    (da : ColumnDivergenceFree O (cutTensor T A)) (db : ColumnDivergenceFree O (cutTensor T B)) :
    ColumnDivergenceFree O (cutTensor T (A \ B)) := by
  intro f cf sf ins i
  have intg (j) : (T (axis j) (axis i)).Integrable (partialD j f) := by
    letI := variation_finite (T (axis j) (axis i))
    exact ((cf.continuous_fderiv (by decide)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (sf.fderiv_apply ℝ _)
  let row (S : Set (Space k)) := ∑ j, ∫ᵛ x in S, partialD j f x ∂•(T (axis j) (axis i))
  have eq : row (A \ B) = row A - row B := by
    unfold row
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => VectorMeasure.setIntegral_sdiff ma mb
      (intg j).integrableOn inc
  change row (A \ B)=0
  rw [eq,show row A=0 from da f cf sf ins i,show row B=0 from db f cf sf ins i,sub_self]

variable (V : MixedChartWindow 2) (i : Fin 3) (u : V.Entry)

/-- The cut along an affine seam, for a canonical mixed Hessian. The cut
by either open half-plane is itself a full mixed Hessian on this window,
so its columns are divergence-free against all compactly supported C¹
tests. -/
theorem open_cut_of_affine_seam (n a : Space 2 →L[ℝ] ℝ) (b : ℝ)
    (aff : ∀ x ∈ V.domain, n x=0 → u.val x=a x+b) {x : Space 2} (hx : x ∈ V.domain) (nx : n x=0)
    (v : Space 2) (unit : n v=1) {O : Set (Space 2)} (ho : IsOpen O) (inc : O ⊆ interior V.region) :
    ColumnDivergenceFree O (cutTensor (fun v w => V.mixedHessianTensor i (fun _ => u) v w) {y | 0<n y}) := by
  obtain ⟨p,B,minor,edge,maximal⟩ := exists_extreme_on_seam V.isOpen u.property n a b aff hx nx v
  let F : V.Entry := ⟨extendHalf n p B u.val,convexOn_extendHalf V.isOpen u.property n p B minor edge⟩
  have eq := tensor_extendHalf_eq V i u n p B minor edge v unit maximal
  have same : cutTensor (fun v w => V.mixedHessianTensor i (fun _ => u) v w) {y | 0<n y} =
      fun v w => V.mixedHessianTensor i (fun _ => F) v w := funext fun v => funext fun w => eq v w
  rw [same]
  exact V.canonical_tensor_divergence i (fun _ => F) ho inc

/-- The closed half-plane follows by subtracting the opposite open half
from the full canonical tensor. This includes the stress on the seam. -/
theorem closed_cut_of_affine_seam (n a : Space 2 →L[ℝ] ℝ) (b : ℝ)
    (aff : ∀ x ∈ V.domain, n x=0 → u.val x=a x+b) {x : Space 2} (hx : x ∈ V.domain) (nx : n x=0)
    (v : Space 2) (unit : n v=1) {O : Set (Space 2)} (ho : IsOpen O) (inc : O ⊆ interior V.region) :
    ColumnDivergenceFree O (cutTensor (fun v w => V.mixedHessianTensor i (fun _ => u) v w) {y | 0≤n y}) := by
  let T (v w : Space 2) := V.mixedHessianTensor i (fun _ => u) v w
  have opposite := open_cut_of_affine_seam V i u (-n) a b
    (fun x hx nz => aff x hx (by simpa using nz)) hx (by simpa using nx) (-v) (by simpa using unit) ho inc
  have whole : ColumnDivergenceFree O (cutTensor T univ) := by
    have eq : cutTensor T univ = T := funext fun v => funext fun w => VectorMeasure.restrict_univ _
    rw [eq]
    exact V.canonical_tensor_divergence i (fun _ => u) ho inc
  have comp := column_cut_sdiff T MeasurableSet.univ (isOpen_lt continuous_const (-n).continuous).measurableSet
    (subset_univ _) whole opposite
  have eq : (univ \ {y | 0 < (-n) y}) = {y | 0 ≤ n y} := by ext; simp
  rwa [eq] at comp

/-- The stress carried on the dividing line separately has zero divergence. -/
theorem seam_cut_of_affine (n a : Space 2 →L[ℝ] ℝ) (b : ℝ)
    (aff : ∀ x ∈ V.domain, n x=0 → u.val x=a x+b) {x : Space 2} (hx : x ∈ V.domain) (nx : n x=0)
    (v : Space 2) (unit : n v=1) {O : Set (Space 2)} (ho : IsOpen O) (inc : O ⊆ interior V.region) :
    ColumnDivergenceFree O (cutTensor (fun v w => V.mixedHessianTensor i (fun _ => u) v w) {y | n y=0}) := by
  have clo := closed_cut_of_affine_seam V i u n a b aff hx nx v unit ho inc
  have op := open_cut_of_affine_seam V i u n a b aff hx nx v unit ho inc
  have diff := column_cut_sdiff _ (measurableSet_le measurable_const n.continuous.measurable)
    (measurableSet_lt measurable_const n.continuous.measurable)
    (show {y | 0<n y} ⊆ {y | 0≤n y} from fun y h => (show 0<n y from h).le) clo op
  have eq : {y | 0≤n y} \ {y | 0<n y} = {y | n y=0} := by
    ext y
    change (0≤n y ∧ ¬0<n y) ↔ n y=0
    exact ⟨fun h => le_antisymm (not_lt.mp h.2) h.1,fun h => by simp [h]⟩
  rwa [eq] at diff

end AFEquality.WallEdge
