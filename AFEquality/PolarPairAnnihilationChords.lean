/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolarPairAnnihilationLineMass
import AFEquality.PolarPairAnnihilationKernel

/-! Construction of a measurable positive bending measure on every chord
of a local convex chart entry. -/

noncomputable section
namespace AFEquality.Extrusion.PolarPair
open Set Metric MeasureTheory NullExtremeInterior
open scoped ContDiff NNReal ENNReal
variable {Y : Type*} [MeasurableSpace Y]

private def lineWindow (l r : ℝ) (lt : l < r) : MixedChartWindow 1 where
  domain := univ
  isOpen := isOpen_univ
  convex := convex_univ
  region := lineCoord ⁻¹' Icc l r
  compact := lineCoord.toHomeomorph.isCompact_preimage.mpr isCompact_Icc
  nonempty := ⟨lineCoord.symm l,by simpa using (left_mem_Icc.mpr lt.le)⟩
  subset := subset_univ _

theorem exists_chord_bend (W : MixedChartWindow 3) (i : Fin 4) (g : W.Entry)
    (l r : ℝ) (lt : l < r) (b d : Y → Space 3) (mb : Measurable b) (md : Measurable d)
    (D : ℝ) (hD : 0 ≤ D) (bd : ∀ y, ‖d y‖ ≤ D)
    (box : ∀ y s, s ∈ Ioo l r → b y+s • d y ∈ W.region) :
    ∃ k : Y → Measure ℝ, Measurable k ∧ (∃ K : ℝ≥0, ∀ y, k y univ ≤ K) ∧
      ∀ y, IsFiniteMeasure (k y) ∧ IsBendOn (fun s => g.val (b y+s • d y)) (Ioo l r) (k y) := by
  let V := lineWindow l r lt
  let g' := chartFunction i (W.representative i g)
  have cv : ConvexOn ℝ univ g' := convexOn_chartFunction i _
  let F (y : Y) : V.Entry := ⟨fun t => g' (b y+lineCoord t • d y), by
    constructor
    · exact convex_univ
    · intro x _ z _ u v hu hv hsum
      change g' (b y + lineCoord (u • x+v • z) • d y) ≤ _
      have eq : b y + lineCoord (u • x+v • z) • d y =
          u • (b y+lineCoord x • d y) + v • (b y+lineCoord z • d y) := by
        simp only [map_add,map_smul,smul_eq_mul,smul_add,smul_smul,add_smul]
        have base : u • b y + v • b y = b y := by rw [← add_smul,hsum,one_smul]
        conv_lhs => lhs; rw [← base]
        abel
      rw [eq]
      exact cv.2 (mem_univ _) (mem_univ _) hu hv hsum⟩
  let κ := fun y => bendMeasure V (F y)
  have interval : lineCoord '' interior V.region = Ioo l r := by
    change lineCoord.toHomeomorph '' interior (lineCoord.toHomeomorph ⁻¹' Icc l r) = _
    rw [lineCoord.toHomeomorph.image_interior, lineCoord.toHomeomorph.surjective.image_preimage,interior_Icc]
  have bend (y) : IsBendOn (fun s => g' (b y+s • d y)) (Ioo l r) (κ y) := by
    have h := bendMeasure_isBendOn V (F y)
    rw [interval] at h
    simpa only [F,Function.comp_def,ContinuousLinearEquiv.apply_symm_apply] using h
  have joint : Measurable (fun z : Y × ℝ => g' (b z.1+z.2 • d z.1)) :=
    (continuousOn_univ.mp (cv.continuousOn isOpen_univ)).measurable.comp
      ((mb.comp measurable_fst).add (measurable_snd.smul (md.comp measurable_fst)))
  letI (y : Y) : IsFiniteMeasure (κ y) := inferInstanceAs (IsFiniteMeasure (bendMeasure V (F y)))
  have thick := W.compact.cthickening (r := D)
  obtain ⟨M,hM⟩ := thick.exists_bound_of_continuousOn
    ((continuousOn_univ.mp (cv.continuousOn isOpen_univ)).continuousOn)
  let Q := lineCoord ⁻¹' Icc (-2*M) (2*M)
  have cQ : IsCompact Q := lineCoord.toHomeomorph.isCompact_preimage.mpr isCompact_Icc
  have kBound (y) : κ y univ ≤ volume Q := by
    refine bendMeasure_bound V (F y) M (fun _ _ _ _ => mem_univ _) ?_
    intro x hx t ht
    have hx' : lineCoord x ∈ Ioo l r := interval ▸ mem_image_of_mem lineCoord hx
    let z := b y+lineCoord x • d y
    have near : dist (z+t • d y) z ≤ D := by
      simpa only [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs] using
        (mul_le_mul ht (bd y) (norm_nonneg _) zero_le_one).trans_eq (one_mul D)
    have h := hM (z+t • d y) (mem_cthickening_of_dist_le _ z D _ (box y _ hx') near)
    have split : b y+lineCoord (x+t • MixedChartWindow.coordinateAxis 0) • d y = z+t • d y := by
      simp [z,lineCoord,MixedChartWindow.coordinateAxis,add_smul,add_assoc]
    change |g' (b y+lineCoord (x+t • MixedChartWindow.coordinateAxis 0) • d y)| ≤ M
    rw [split]; exact h
  refine ⟨fun y => (κ y).restrict (Ioo l r),bend_measurable isOpen_Ioo κ _ joint bend,
    ⟨(volume Q).toNNReal,fun y => ?_⟩,fun y => ⟨inferInstance,?_⟩⟩
  · rw [ENNReal.coe_toNNReal cQ.measure_lt_top.ne]
    exact ((Measure.restrict_le_self : (κ y).restrict (Ioo l r) ≤ κ y) univ).trans (kBound y)
  ·
    intro φ smooth comp sub
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht =>
      image_eq_zero_of_notMem_tsupport fun h => ht (sub h)),bend y φ smooth comp sub]
    apply integral_congr_ae
    filter_upwards with s
    by_cases hs : s ∈ Ioo l r
    · rw [show g' (b y+s • d y) = g.val _ from W.representative_eq i g (box y s hs)]
    · have z : deriv (deriv φ) s = 0 := deriv_of_notMem_tsupport fun h => hs (sub (tsupport_deriv_subset h))
      simp [z]

end AFEquality.Extrusion.PolarPair
