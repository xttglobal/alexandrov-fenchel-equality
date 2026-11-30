/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallCutPatch
import AFEquality.RulingGapExclusion
import AFEquality.WallEdgeWindow

/-! Affinity along a closed segment of the wall boundary, including its
endpoints. The normal can be chosen separately at each interior point. -/

noncomputable section
namespace AFEquality.Extrusion.WallCut
open Set Metric Filter MeasureTheory WallLeaf MixedChartWindow WallEdge
open scoped Topology RealInnerProductSpace

theorem edge_secants_of_closed_cut (V : MixedChartWindow 2) (U : V.Entry)
    {L D : Set (Space 2)} (mL : MeasurableSet L)
    (div : ColumnDivergenceFree D (fun v w => cutCofactor V U L v w))
    (e : Space 2 ≃ᵃⁱ[ℝ] Space 2) {r : ℝ} (within : e '' ball 0 r ⊆ D)
    (reg : D ⊆ interior V.region) (picture : ∀ x ∈ ball 0 r, e x ∈ L ↔ x 1 ≤ 0) :
    EdgeSecants (U.val ∘ e) (ball 0 r) := by
  let A := frameWindow V e
  let f := frameEntry V e U
  let H := planarHessian A 0 f
  let P : Set (Space 2) := ball 0 r
  let J := {x : Space 2 | x 1 ≤ 0}
  have mj : MeasurableSet J := measurableSet_le (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.measurable measurable_const
  have rotated := (rotate_divergence_iff e (cutCofactor V U L)).mpr div
  have inc : P ⊆ e ⁻¹' D := image_subset_iff.mp within
  have inside : P ⊆ interior A.region := interior_maximal (fun x h => show e x ∈ V.region from interior_subset (reg (inc h))) isOpen_ball
  have cv := f.property.subset (inside.trans (interior_subset.trans A.subset)) (convex_ball ..)
  have hess : IsHessianOn H f.val P := fun i j ζ hζ => planarHessian_distribution A 0 f i j ζ
    ⟨hζ.1,hζ.2.1,hζ.2.2.trans inside⟩
  have closed : ColumnDivergenceFree P (fun v w => cutCofactor A f J v w) := by
    apply divergence_of_local_multiple isOpen_ball.measurableSet inc rotated 1 one_ne_zero
    intro v w
    rw [one_smul,cut_on_ball V U mL e mj picture]
    exact (VectorMeasure.restrict_smul (2:ℝ)).symm
  have smooth : DivergenceFreeOn (restrict (cofactor H) J) P := by
    intro i ζ test
    have z := closed ζ (test.1.of_le (by decide)) test.2.1 test.2.2 i
    have eq (j) : restrict (cofactor H) J i j = cutCofactor A f J (axis j) (axis i) := by
      dsimp only [H,WallEdge.restrict]
      rw [cofactor_planarHessian]
      change ((2:ℝ) • (A.mixedHessianTensor 0 _ (axis i) (axis j))).restrict J = _
      rw [VectorMeasure.restrict_smul,A.mixedHessianTensor_symm 0 _ (axis i) (axis j)]; rfl
    simpa only [action,eq,partialD,axis] using (show (∑ j, ∫ᵛ x, partialD j ζ x
      ∂•(restrict (cofactor H) J i j)) = 0 from by simp_rw [eq]; exact z)
  have side := hess.cofactor_divergenceFree.restrict_compl mj smooth
  have comp : Jᶜ = upper := by ext x; change (¬ x 1 ≤ 0) ↔ 0 < x 1; exact not_le
  rw [comp] at side
  intro a b z sub hz
  exact convex_secant_of_normal_row isOpen_ball hess cv (side 1) sub hz

/-- The frame may vary with the point. Affine germs in axis coordinates
give affine germs of the restriction to the original segment parameter. -/
theorem affine_boundary_segment (V : MixedChartWindow 2) (U : V.Entry) {L D : Set (Space 2)}
    (mL : MeasurableSet L) (od : IsOpen D) (reg : D ⊆ interior V.region)
    (div : ColumnDivergenceFree D (fun v w => cutCofactor V U L v w))
    {a b : Space 2} (seg : segment ℝ a b ⊆ D)
    (support : ∀ t ∈ Ioo (0:ℝ) 1, let y := AffineMap.lineMap a b t
      ∃ n : Space 2, ‖n‖=1 ∧ (L =ᶠ[𝓝 y] {z | ⟪n,z⟫ ≤ ⟪n,y⟫}) ∧
        ⟪n,a⟫=⟪n,y⟫ ∧ ⟪n,b⟫=⟪n,y⟫) :
    ∀ t ∈ Icc (0:ℝ) 1, U.val (AffineMap.lineMap a b t) = (1-t)*U.val a+t*U.val b := by
  let z := AffineMap.lineMap (k:=ℝ) a b
  have cz : Continuous z := z.continuous_of_finiteDimensional
  have domain : ∀ t ∈ Icc (0:ℝ) 1, z t ∈ D := fun t ht => seg (lineMap_mem_segment ℝ a b ht)
  obtain ⟨α,β,h⟩ := Parabolic.affine_on_preconnected_of_local (f:=U.val ∘ z) isPreconnected_Ioo (by
    intro t ht
    obtain ⟨n,unit,half,na,nb⟩ := support t ht
    let y := z t
    let e := chordFrame y (-n)
    have un : ‖-n‖=1 := by simpa using unit
    have atY : Tendsto e (𝓝 0) (𝓝 y) := (chordFrame_zero y (-n)) ▸ e.continuous.continuousAt
    have inD := od.mem_nhds (domain t ⟨ht.1.le,ht.2.le⟩)
    have near : ∀ᶠ x in 𝓝 (0 : Space 2), e x ∈ D ∧ (e x ∈ L ↔ x 1 ≤ 0) := by
      filter_upwards [atY inD,half.comp_tendsto atY] with x hx eq
      have height := chordFrame_height y (-n) un x
      simp only [inner_neg_left] at height
      exact ⟨hx,eq.to_iff.trans (by change ⟪n,e x⟫ ≤ ⟪n,y⟫ ↔ _; constructor <;> intro h <;> linarith)⟩
    obtain ⟨r,rp,within⟩ := Metric.mem_nhds_iff.mp near
    have sec := edge_secants_of_closed_cut V U mL div e (image_subset_iff.mpr (fun x hx => (within hx).1))
      reg (fun x hx => (within hx).2)
    obtain ⟨A,B,aff⟩ := affine_on_ball_seam rp (U.val ∘ e) sec
    have ot : e.symm (z t)=0 := e.injective (by rw [e.apply_symm_apply]; exact (chordFrame_zero ..).symm)
    have ball_mem : ∀ᶠ v in 𝓝 t, e.symm (z v) ∈ ball 0 r :=
      (e.symm.continuous.comp cz).continuousAt (isOpen_ball.mem_nhds (ot ▸ mem_ball_self rp))
    have line (v : ℝ) : ⟪n,z v⟫ = ⟪n,y⟫ := by
      calc
        _ = (1-v)*⟪n,a⟫+v*⟪n,b⟫ := by rw [show z v = _ from AffineMap.lineMap_apply_module a b v,inner_add_right,real_inner_smul_right,real_inner_smul_right]
        _ = (1-v)*⟪n,y⟫+v*⟪n,y⟫ := congrArg₂ (fun h k : ℝ => (1-v)*h+v*k) na nb
        _ = _ := by ring
    have axis_zero (v : ℝ) : (e.symm (z v)) 1 = 0 := by
      have hh := chordFrame_height y (-n) un (e.symm (z v))
      change ⟪-n,y⟫ - ⟪-n,e (e.symm (z v))⟫ = _ at hh
      rw [e.apply_symm_apply,inner_neg_left,inner_neg_left] at hh
      linarith only [line v,hh]
    let a₀ := A (e.symm a)
    let b₀ := A (e.symm b)
    have param (v : ℝ) : A (e.symm (z v)) = (1-v)*a₀+v*b₀ := by
      change A (e.symm.toAffineEquiv.toAffineMap (AffineMap.lineMap a b v)) = _
      rw [AffineMap.apply_lineMap,AffineMap.lineMap_apply_module,map_add,map_smul,map_smul]; rfl
    refine ⟨b₀-a₀,a₀+B,?_⟩
    filter_upwards [ball_mem] with v hv
    have val := aff (e.symm (z v)) hv (axis_zero v)
    change U.val (e (e.symm (z v))) = A (e.symm (z v))+B at val
    rw [e.apply_symm_apply,param] at val
    change U.val (z v) = _; linarith only [val])
  have whole : EqOn (U.val ∘ z) (fun t => α*t+β) (Icc 0 1) :=
    (show EqOn _ _ _ from h).of_subset_closure ((U.property.continuousOn V.isOpen).comp cz.continuousOn
      (fun t ht => V.subset (interior_subset (reg (domain t ht)))))
      (by fun_prop) Ioo_subset_Icc_self (by rw [closure_Ioo (by norm_num : (0:ℝ)≠1)])
  have h0 := whole (show (0:ℝ) ∈ Icc 0 1 by simp)
  have h1 := whole (show (1:ℝ) ∈ Icc 0 1 by simp)
  simp only [Function.comp_apply,z,AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one,mul_zero,zero_add,mul_one] at h0 h1
  intro t ht
  change (U.val ∘ z) t = _
  rw [whole ht,h0,h1]; ring

end AFEquality.Extrusion.WallCut
