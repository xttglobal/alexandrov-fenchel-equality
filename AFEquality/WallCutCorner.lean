/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallCutNormal
import AFEquality.WallCutDomination
import AFEquality.WallCornerAssembly

/-! Both vessels at a transverse crossing. -/

noncomputable section
namespace AFEquality.Extrusion.WallCut
open Set MeasureTheory Filter Metric WallLeaf MixedChartWindow
open scoped Topology RealInnerProductSpace

private theorem independent_normals {n m : Space 2} (un : ‖n‖=1) (um : ‖m‖=1)
    (tr : |⟪n,m⟫| < 1) : LinearIndependent ℝ ![n,m] := by
  rw [linearIndependent_fin2]
  change m ≠ 0 ∧ ∀ a : ℝ, a • m ≠ n
  refine ⟨fun z => by simpa [z] using um,?_⟩
  rintro a rfl
  rw [norm_smul,um,mul_one,Real.norm_eq_abs] at un
  rw [real_inner_smul_left,inner_self_eq_one_of_norm_eq_one um,mul_one,un] at tr
  exact tr.false

private theorem cut_scale {n : ℕ} {T : Stress n} {D : Set (Space n)} {a : ℝ} (nz : a ≠ 0) :
    ColumnDivergenceFree D (fun v w => a • T v w) ↔ ColumnDivergenceFree D T := by
  constructor <;> intro h f hf cf supp b
  · have z := h f hf cf supp b
    simp only [VectorMeasure.integral_smul_vectorMeasure,smul_eq_mul,← Finset.mul_sum] at z
    exact (mul_eq_zero.mp z).resolve_left nz
  · simp only [VectorMeasure.integral_smul_vectorMeasure,smul_eq_mul,← Finset.mul_sum,h f hf cf supp b,mul_zero]

/-- Each closed-flat minorant bounds the normal mass through the whole
sector, with the opposite edge included. -/
theorem cut_normal_quadratic (W : MixedChartWindow 3) (hit : (plane ⁻¹' W.region).Nonempty)
    (g u : W.Entry) (G : Kink W g) {F : Set (Space 2)} (mF : MeasurableSet F)
    {c n : Space 2} (unit : ‖n‖=1) (side : ∀ z ∈ F, ⟪n,z⟫ ≤ ⟪n,c⟫)
    {D : Set (Space 3)} (od : IsOpen D) (inside : D ⊆ interior W.region) (mem : plane c ∈ D)
    (div : ColumnDivergenceFree D (vessel W g u F)) :
    let V := sectionWindow W hit
    let U := sectionEntry W hit u
    ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      ((V.mass 0 (Fin.cons (V.rankOneQuadratic n) (fun _ => U))).restrict (F ∩ G.flat)).real
        (ball c r) ≤ C*r^2 := by
  intro V U
  obtain ⟨C,bound⟩ := vessel_normal_bound W g u mF unit side od mem div
  obtain ⟨s,hs,ss⟩ := Metric.isOpen_iff.mp (od.preimage plane_embedding.continuous) c mem
  refine ⟨3*C/G.k,?_⟩
  filter_upwards [bound,(gt_mem_nhds hs).filter_mono nhdsWithin_le_nhds] with r hr small
  have inc : plane '' ball c r ⊆ interior W.region := (image_subset_iff.mpr
    ((ball_subset_ball small.le).trans ss)).trans inside
  have cmp := (vessel_dominates W hit g u G mF isOpen_ball.measurableSet inc n).trans hr
  let L := F ∩ G.flat
  have mL : MeasurableSet L := mF.inter G.measurable_flat
  change ((G.k:ℝ)/6)*((2:ℝ) • ((V.mixedHessianTensor 0 (fun _ => U) n n).restrict L)) (ball c r) ≤ _ at cmp
  rw [_root_.smul_apply,smul_eq_mul,VectorMeasure.restrict_apply _ mL isOpen_ball.measurableSet,
    V.mixedHessianTensor_diagonal,Measure.toSignedMeasure_apply_measurable (isOpen_ball.measurableSet.inter mL)] at cmp
  rw [measureReal_restrict_apply isOpen_ball.measurableSet,div_mul_eq_mul_div,le_div_iff₀ (show (0:ℝ)<G.k from G.positive)]
  linarith only [cmp]

/-- The edge divergence identity at a corner, with the two divergence
hypotheses belonging to the contact vessels. Point removal is applied to the
canonical cut itself. -/
theorem corner_divergence (W : MixedChartWindow 3) (hit : (plane ⁻¹' W.region).Nonempty)
    (f g u : W.Entry) (F : Kink W f) (G : Kink W g) {c n m : Space 2}
    (un : ‖n‖=1) (um : ‖m‖=1) (tr : |⟪n,m⟫|<1)
    (fs : ∀ z ∈ F.flat, ⟪n,z⟫ ≤ ⟪n,c⟫) (gs : ∀ z ∈ G.flat, ⟪m,z⟫ ≤ ⟪m,c⟫)
    {D : Set (Space 3)} (od : IsOpen D) (inside : D ⊆ interior W.region) (mem : plane c ∈ D)
    (df : ColumnDivergenceFree D (vessel W g u F.flat))
    (dg : ColumnDivergenceFree D (vessel W f u G.flat))
    {P : Set (Space 2)} (off : ColumnDivergenceFree (P \ {c}) (wallStress W hit u (F.flat ∩ G.flat))) :
    ColumnDivergenceFree P (wallStress W hit u (F.flat ∩ G.flat)) := by
  let V := sectionWindow W hit
  let U := sectionEntry W hit u
  let L := F.flat ∩ G.flat
  let S := cutTensor (fun v w => V.mixedHessianTensor 0 (fun _ => U) v w) L
  apply (cut_scale (T:=S) (a:=2) (by norm_num)).mpr
  apply WallStress.remove_corner_of_two_normals V 0 (fun _ => U) ![n,m] (independent_normals un um tr)
    (F.measurable_flat.inter G.measurable_flat) c _ ((cut_scale (T:=S) (a:=2) (by norm_num)).mp off)
  intro j
  fin_cases j
  · exact cut_normal_quadratic W hit g u G F.measurable_flat un fs od inside mem df
  · change ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      ((V.mass 0 (Fin.cons (V.rankOneQuadratic m) (fun _ => U))).restrict (F.flat ∩ G.flat)).real
        (ball c r) ≤ C*r^2
    rw [inter_comm F.flat G.flat]
    exact cut_normal_quadratic W hit f u F G.measurable_flat um gs od inside mem dg

end AFEquality.Extrusion.WallCut
