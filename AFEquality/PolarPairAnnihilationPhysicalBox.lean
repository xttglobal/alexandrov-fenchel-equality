/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolarPairAnnihilationBox
import AFEquality.PolarPairAnnihilationLabels
import AFEquality.ConjugateHessianDisintegrationLabels

/-! The canonical transverse stress in the conjugate chord chart,
with the label measure transported to its open label set. -/

noncomputable section
namespace AFEquality.Extrusion.PolarPair
open Set Metric Filter MeasureTheory Matrix WallEdge MixedChartWindow NullExtremeInterior
open scoped Topology NNReal ENNReal
open ConjugateHessianDisintegration

private theorem lifted_symm {E : Mat 2} (sym : Eᵀ = E) (w : Vec 2) :
    (lifted w E)ᵀ = lifted w E := by
  have cs : (cofactor E)ᵀ = cofactor E := by
    ext a b
    have swap : E 1 0 = E 0 1 := congrFun (congrFun sym 0) 1
    fin_cases a <;> fin_cases b <;> simp [cofactor,swap]
  simp [lifted,Matrix.transpose_mul,cs,Matrix.mul_assoc]

set_option maxHeartbeats 1000000 in
theorem physical_transverse_pair_of_represents (W : MixedChartWindow 3) (i : Fin 4) (f g : W.Entry)
    {P : ChordPatch W.domain f.val} (S : Source P) (H : Tensor 3) (hh : IsHessianOn H f.val P.O)
    (sub : S.N ⊆ interior W.region)
    (represents : RepresentsHessian H S.N (S.β.prod (volume.restrict S.I))
      (fun z => chartPoint (S.Y.indicator P.w) z.1 z.2)
      (fun z => lifted (fun j => S.Y.indicator P.w z.1 j) (S.E₀ z.1 + z.2 • S.E₁ z.1))) :
    let β' := S.β.comap (Subtype.val : S.Y → Space 2)
    β' ≠ 0 ∧ ∃ k : S.Y → Measure ℝ, Measurable k ∧ (∃ K : ℝ≥0, ∀ y, k y univ ≤ K) ∧
      (∀ y, IsFiniteMeasure (k y) ∧ IsBendOn (fun s => g.val (chartPoint P.w y s)) S.I (k y)) ∧
      ∀ ζ, TestOn S.N ζ → ∀ a c : Fin 2,
        stressTest W i (Fin.cons g (fun _ => f)) (transverseTest ζ (fun x j => P.slope x j) a c) =
          ∫ y : S.Y, ∫ s, ζ (chartPoint P.w y s) * (S.E₀ y a c+s*S.E₁ y a c)/6 ∂(k y) ∂β' := by
  let β' := S.β.comap (Subtype.val : S.Y → Space 2)
  let b := fun y : S.Y => atHeight y.val 0
  let labelSlope := fun (y : S.Y) (j : Fin 2) => P.w y.val j
  let w := fun x (j : Fin 2) => P.slope x j
  let A := fun y : S.Y => S.E₀ y.val
  let B := fun y : S.Y => S.E₁ y.val
  have ym : MeasurableSet S.Y := isOpen_ball.measurableSet
  have mp := subtype_labels_preserving ym S.β_carried
  refine ⟨subtype_labels_nonzero ym S.β_carried S.β_ne_zero,?_⟩
  have dir (y : S.Y) : chordVector (labelSlope y) = atHeight (P.w y.val) 1 := by
    ext j; fin_cases j <;> simp [chordVector,direction,labelSlope,atHeight]
  have xp (y : S.Y) (s : ℝ) : chordPoint b labelSlope (y,s) = chartPoint P.w y.val s := by
    rw [chartPoint_eq_line,chordPoint,dir]
  have meb : Measurable b :=
    continuous_atHeight.measurable.comp (measurable_subtype_coe.prodMk measurable_const)
  have med : Measurable (fun y => chordVector (labelSlope y)) := by
    simp_rw [dir]
    exact continuous_atHeight.measurable.comp
      ((P.continuous_w S.base_inside).restrict.measurable.prodMk measurable_const)
  obtain ⟨R,hR⟩ := S.bound
  obtain ⟨D,bd⟩ := (isCompact_closedBall (0 : Space 2) R).exists_bound_of_continuousOn
    ((continuous_atHeight.comp (continuous_id.prodMk continuous_const)).continuousOn :
      ContinuousOn (fun u : Space 2 => atHeight u 1) _)
  have bounded (y : S.Y) : ‖chordVector (labelSlope y)‖ ≤ |D| := by
    rw [dir]
    exact (bd _ (mem_closedBall_zero_iff.mpr (hR _ y.property))).trans (le_abs_self _)
  have fit (y : S.Y) (s : ℝ) (hs : s ∈ S.I) : chordPoint b labelSlope (y,s) ∈ S.N :=
    xp y s ▸ ⟨(y.val,s),⟨y.property,hs⟩,rfl⟩
  have high (y : S.Y) (s : ℝ) (hs : chordPoint b labelSlope (y,s) ∈ S.N) : s ∈ S.I := by
    rw [xp] at hs
    rcases hs with ⟨⟨y',t⟩,⟨_,ht⟩,eq⟩
    have es := congrArg (fun x : Space 3 => x 2) eq
    change atHeight _ t 2 = atHeight _ s 2 at es
    simp only [height_atHeight] at es
    exact es ▸ ht
  have project (y : S.Y) (s : ℝ) (hs : s ∈ S.I) : P.slope (chordPoint b labelSlope (y,s)) = P.w y := by
    rw [xp]
    exact P.along _ (S.base_inside _ y.property) _ (S.fit _ y.property _ (Ioo_subset_Icc_self hs))
      (P.forward_line (S.base_inside _ y.property) s)
  have physical (y : S.Y) (s : ℝ) :
      chartPoint (S.Y.indicator P.w) y.val s = chartPoint P.w y.val s := by
    simp [chartPoint,y.property]
  let rep := represents.subtype_labels S.I ym S.β_carried H S.N _ _
  have repr : RepresentsHessian H S.N (β'.prod (volume.restrict S.I)) (chordPoint b labelSlope)
      (fun z => lifted (labelSlope z.1) (pencil A B z)) := by
    have eqX : chordPoint b labelSlope =
        fun z : S.Y × ℝ => chartPoint (S.Y.indicator P.w) z.1.val z.2 := by
      funext z
      exact (xp z.1 z.2).trans (physical z.1 z.2).symm
    have eqM : (fun z : S.Y × ℝ => lifted (labelSlope z.1) (pencil A B z)) =
        fun z : S.Y × ℝ => lifted (fun j => S.Y.indicator P.w z.1.val j)
          (S.E₀ z.1.val + z.2 • S.E₁ z.1.val) := by
      funext z
      simp [labelSlope,z.1.property,A,B,pencil]
    rw [eqX,eqM]
    exact rep
  have times : ∀ᵐ z ∂β'.prod (volume.restrict S.I), z.2 ∈ S.I :=
    (Measure.quasiMeasurePreserving_snd (μ := β') (ν := volume.restrict S.I)).ae
      (ae_restrict_mem isOpen_Ioo.measurableSet)
  have sy : ∀ᵐ z ∂β'.prod (volume.restrict S.I), (lifted (labelSlope z.1) (pencil A B z))ᵀ =
      lifted (labelSlope z.1) (pencil A B z) := by
    filter_upwards with z
    obtain ⟨hA,hB⟩ := S.coefficients_symmetric z.1.val
    exact lifted_symm (hA.add (hB.smul z.2)) _
  have hh' : IsHessianOn H f.val S.N := fun a c ζ t =>
    hh a c ζ ⟨t.1,t.2.1,t.2.2.trans S.N_inside⟩
  have cw : ContinuousOn w S.N := continuousOn_pi.mpr fun j =>
    (PiLp.continuous_apply 2 _ j).comp_continuousOn (P.continuousSlope.mono S.N_inside)
  have out := exists_transverse_pair β' (l := -S.radius) (r := S.radius) (by linarith [S.pos])
    b labelSlope meb med A B (fun a c => (S.E₀_measurable a c).comp measurable_subtype_coe)
    (fun a c => (S.E₁_measurable a c).comp measurable_subtype_coe) |D| (abs_nonneg _) bounded
    (fun a c => mp.integrable_comp_of_integrable (S.E₀_integrable a c))
    (fun a c => mp.integrable_comp_of_integrable (S.E₁_integrable a c))
    W i f g H S.open_N sub hh' (fun y s hs => interior_subset (sub (fit y s hs))) high repr sy w cw
    (times.mono fun z hz => congrArg (fun v : Space 2 => (fun j => v j)) (project _ _ hz))
  simpa only [xp,A,B,w,β',ConjugateHessianDisintegration.Source.I] using out

end AFEquality.Extrusion.PolarPair
