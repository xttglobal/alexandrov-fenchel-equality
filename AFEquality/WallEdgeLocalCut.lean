/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallEdgeConverse
import AFEquality.WallEdgeWindow

/-! The closed common-chord cut using only data inside its open ball. -/

noncomputable section
namespace AFEquality.WallEdge
open Set Filter MeasureTheory Metric
open Extrusion Extrusion.MixedChartWindow
open scoped Topology ContDiff

/-- The converse edge lemma on the neighborhood in the common-chord
argument. Neither affinity nor the secant condition is needed outside
the chosen ball, even when the chart has a larger domain. -/
theorem closed_cut_of_local_secants (V : MixedChartWindow 2) (i : Fin 3) (u : V.Entry)
    {R : ℝ} (hr : 0<R) (inc : ball 0 R ⊆ interior V.region)
    (sec : ∀ a b z : ℝ, (∀ s ∈ Icc a b, point s 0 ∈ ball 0 R) → z ∈ Icc a b →
      (b-a)*(u.val (point z 0)-u.val (point a 0))=(z-a)*(u.val (point b 0)-u.val (point a 0))) :
    ColumnDivergenceFree (ball 0 R)
      (cutTensor (fun v w => V.mixedHessianTensor i (fun _ => u) v w) {x | 0≤x 1}) := by
  obtain ⟨a,b,aff⟩ := affine_on_ball_seam hr u.val sec
  intro f cf sf support index
  have sub : tsupport f ∪ {0} ⊆ ball (0 : Space 2) R :=
    union_subset support (singleton_subset_iff.mpr (mem_ball_self hr))
  obtain ⟨K,ck,inside,Ksub⟩ := exists_compact_between (sf.union isCompact_singleton) isOpen_ball sub
  have inset : tsupport f ⊆ interior K := subset_union_left.trans inside
  have K0 : 0 ∈ K := interior_subset (inside (Or.inr (mem_singleton _)))
  let W : MixedChartWindow 2 := ⟨ball 0 R,isOpen_ball,convex_ball ..,K,ck,⟨0,K0⟩,Ksub⟩
  let g : W.Entry := ⟨u.val,u.property.subset (inc.trans (interior_subset.trans V.subset)) (convex_ball ..)⟩
  let n : Space 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have cut := closed_cut_of_affine_seam W i g n a b aff (x := 0) (mem_ball_self hr)
    (map_zero n) (axis 1) (by simp [n,axis]) (O := interior K) isOpen_interior Subset.rfl
  have z := cut f cf sf inset index
  let H := {x : Space 2 | 0 ≤ x 1}
  have mH : MeasurableSet H := measurableSet_le measurable_const n.continuous.measurable
  let T := V.mixedHessianTensor i (fun _ => u)
  let S := W.mixedHessianTensor i (fun _ => g)
  have eq (v w : Space 2) : ((T v w).restrict H).restrict (interior K) =
      ((S v w).restrict H).restrict (interior K) := by
    ext D md
    simp only [VectorMeasure.restrict_apply _ isOpen_interior.measurableSet md,
      VectorMeasure.restrict_apply _ mH (md.inter isOpen_interior.measurableSet)]
    exact tensor_subwindow V W i u g (Ksub.trans (inc.trans interior_subset)) (fun _ _ => rfl)
      ((md.inter isOpen_interior.measurableSet).inter mH) (inter_subset_left.trans inter_subset_right) v w
  have localize (j) (μ : SignedMeasure (Space 2)) :
      (∫ᵛ x, partialD j f x ∂•(μ.restrict (interior K))) = ∫ᵛ x, partialD j f x ∂•μ := by
    apply VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero isOpen_interior.measurableSet
    intro y hy
    unfold partialD
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hy (inset h))]
    rfl
  change (∑ j, ∫ᵛ x, partialD j f x ∂•((T (axis j) (axis index)).restrict H))=0
  change (∑ j, ∫ᵛ x, partialD j f x ∂•((S (axis j) (axis index)).restrict H))=0 at z
  rw [← z]
  apply Finset.sum_congr rfl
  intro j _
  rw [← localize j ((T _ _).restrict H),← localize j ((S _ _).restrict H),eq]

end AFEquality.WallEdge
