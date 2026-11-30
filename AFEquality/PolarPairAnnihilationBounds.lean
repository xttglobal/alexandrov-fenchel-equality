/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolarPairAnnihilationBending
import AFEquality.HessianDensity
import AFEquality.HessianCalculus

/-! Uniform domination of the chordwise integration-by-parts test on a
bounded pencil box. -/

noncomputable section
namespace AFEquality.Extrusion.PolarPair
open Set MeasureTheory Filter MixedChartWindow WallEdge
open scoped ContDiff Topology
variable {Y : Type*} [MeasurableSpace Y]

theorem transverseTest_continuous {O : Set (Space 3)} (op : IsOpen O) {ζ : Space 3 → ℝ}
    (ct : Continuous ζ) (sub : tsupport ζ ⊆ O) {w : Space 3 → Vec 2} (cw : ContinuousOn w O)
    (a b : Fin 2) (p q : Fin 3) : Continuous (transverseTest ζ w a b p q) := by
  have proj (a : Fin 2) (p : Fin 3) : Continuous (fun v : Vec 2 => projection v a p) := by
    fin_cases a <;> fin_cases p <;> simp [projection] <;> fun_prop
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ O
  · have c := cw.continuousAt (op.mem_nhds hx)
    exact (ct.continuousAt.mul ((proj a p).continuousAt.comp c)).mul ((proj b q).continuousAt.comp c)
  · have away : x ∉ tsupport ζ := fun h => hx (sub h)
    have zeroCont : ContinuousAt (fun _ : Space 3 => (0 : ℝ)) x := continuousAt_const
    apply zeroCont.congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp away] with t ht
    simp [transverseTest,ht]

theorem chordTest_second (b : Y → Space 3) (w : Y → Vec 2) (A B : Y → Mat 2) {ζ : Space 3 → ℝ}
    (smooth : ContDiff ℝ ∞ ζ) (a c : Fin 2) (y : Y) (s : ℝ) :
    deriv (deriv (chordTest b w A B ζ a c y)) s =
      (actualHessian ζ (chordPoint b w (y,s)) (chordVector (w y)) (chordVector (w y)) *
        (A y a c+s*B y a c) + 2 * fderiv ℝ ζ (chordPoint b w (y,s)) (chordVector (w y)) * B y a c)/6 := by
  let l := fun t : ℝ => b y+t • chordVector (w y)
  let v := fun t => ζ (l t)
  let e := fun t : ℝ => A y a c + t*B y a c
  have dv (t) : HasDerivAt v (fderiv ℝ ζ (l t) (chordVector (w y))) t := by
    apply ((smooth.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt
    simpa [l] using ((hasDerivAt_id' t).smul_const (chordVector (w y))).const_add (b y)
  have de (t) : HasDerivAt e (B y a c) t := by
    simpa [e] using ((hasDerivAt_id' t).mul_const (B y a c)).const_add (A y a c)
  have hd (t) : HasDerivAt v (deriv v t) t := (dv t).differentiableAt.hasDerivAt
  have cv : ContDiff ℝ ∞ v := smooth.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have d2 := ((contDiff_infty_iff_deriv.mp cv).2.differentiable (by simp) s).hasDerivAt
  have one : deriv (chordTest b w A B ζ a c y) = fun t => (deriv v t * e t + v t * B y a c) / 6 := by
    funext t
    exact (((hd t).mul (de t)).div_const 6).deriv
  rw [one]
  refine Eq.trans (((d2.mul (de s)).add ((hd s).mul_const (B y a c))).div_const 6).deriv ?_
  have two := line_second ζ (smooth.of_le (by decide)) (b y) (chordVector (w y)) s
  change deriv (deriv v) s = _ at two
  rw [two,(dv s).deriv]
  dsimp [e,l,chordPoint]
  ring

/-- On a bounded box, the integral of the absolute second derivative of
the chord test is integrable in the label when both pencil coefficients are. -/
theorem chordTest_integrable (β : Measure Y) [IsFiniteMeasure β] (I : Set ℝ)
    (mi : MeasurableSet I) (finite : volume I ≠ ⊤)
    (b : Y → Space 3) (w : Y → Vec 2) (A B : Y → Mat 2) {ζ : Space 3 → ℝ}
    (smooth : ContDiff ℝ ∞ ζ) (a c : Fin 2)
    (md : Measurable (fun y => chordVector (w y))) (mb : Measurable b)
    (ma : Measurable (fun y => A y a c)) (mk : Measurable (fun y => B y a c))
    (sub : ∀ y, tsupport (chordTest b w A B ζ a c y) ⊆ I)
    (W : MixedChartWindow 3) (box : ∀ y s, s ∈ I → chordPoint b w (y,s) ∈ W.region)
    (r : ℝ) (hr : 0 ≤ r) (radius : ∀ s ∈ I, |s| ≤ r)
    (D : ℝ) (hD : 0 ≤ D) (direction_bound : ∀ y, ‖chordVector (w y)‖ ≤ D)
    (ia : Integrable (fun y => A y a c) β) (ib : Integrable (fun y => B y a c) β) :
    Integrable (fun y => ∫ s, ‖deriv (deriv (chordTest b w A B ζ a c y)) s‖) β := by
  let d := fun z : Y × ℝ => chordVector (w z.1)
  let X := chordPoint b w
  have mx : Measurable X := (mb.comp measurable_fst).add (measurable_snd.smul (md.comp measurable_fst))
  have dd := actualHessian_continuous (smooth.of_le (by decide))
  have fd := smooth.continuous_fderiv (by simp)
  let h := chordTest b w A B ζ a c
  let f := fun z : Y × ℝ => ‖deriv (deriv (h z.1)) z.2‖
  have mf : Measurable f := by
    simp only [f,h,chordTest_second b w A B smooth]
    have cd : Measurable d := md.comp measurable_fst
    have ev : Continuous (fun p : (Space 3 →L[ℝ] ℝ) × Space 3 => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    have ev₂ : Continuous (fun p : Bilinear 3 × Space 3 => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    have h₁ := ev.measurable.comp ((fd.measurable.comp mx).prodMk cd)
    have h₂ := ev.measurable.comp ((ev₂.measurable.comp ((dd.measurable.comp mx).prodMk cd)).prodMk cd)
    exact (((h₂.mul ((ma.comp measurable_fst).add (measurable_snd.mul (mk.comp measurable_fst)))).add
      ((measurable_const.mul h₁).mul (mk.comp measurable_fst))).div_const _).norm
  obtain ⟨h₂,bd₂⟩ := W.compact.exists_bound_of_continuousOn
    (f := (actualHessian ζ : Space 3 → Bilinear 3)) dd.continuousOn
  obtain ⟨h₁,bd₁⟩ := W.compact.exists_bound_of_continuousOn
    (f := (fderiv ℝ ζ : Space 3 → Space 3 →L[ℝ] ℝ)) fd.continuousOn
  let C := fun y => |A y a c| + |B y a c|
  let L := fun y => (|h₂| * D * D * (C y + r * C y) + 2 * |h₁| * D * C y)/6
  have ic : Integrable C β := ia.norm.add ib.norm
  have il : Integrable L β :=
    (((ic.add (ic.const_mul r)).const_mul (|h₂| * D * D)).add (ic.const_mul (2 * |h₁| * D))).div_const 6
  have bound (y : Y) (s : ℝ) (hs : s ∈ I) : f (y,s) ≤ L y := by
    have hy : |A y a c| ≤ C y ∧ |B y a c| ≤ C y :=
      ⟨le_add_of_nonneg_right (abs_nonneg _),le_add_of_nonneg_left (abs_nonneg _)⟩
    let x := chordPoint b w (y,s)
    let v := chordVector (w y)
    have first : ‖fderiv ℝ ζ x v‖ ≤ |h₁| * D :=
      ((fderiv ℝ ζ x).le_opNorm v).trans
        (mul_le_mul ((bd₁ x (box y s hs)).trans (le_abs_self _)) (direction_bound y) (norm_nonneg _) (abs_nonneg _))
    have second : ‖actualHessian ζ x v v‖ ≤ |h₂| * D * D :=
      ((actualHessian ζ x).le_opNorm₂ v v).trans (by
        gcongr
        · exact (bd₂ x (box y s hs)).trans (le_abs_self _)
        all_goals exact direction_bound y)
    have entry : ‖A y a c+s*B y a c‖ ≤ C y+r*C y := (norm_add_le ..).trans (by
      rw [norm_mul]; exact add_le_add hy.1 (mul_le_mul (radius s hs) hy.2 (abs_nonneg _) hr))
    simp only [f,h,chordTest_second b w A B smooth,norm_div]
    change ‖actualHessian ζ x v v * _ + 2 * fderiv ℝ ζ x v * _‖ / ‖(6:ℝ)‖ ≤ _
    rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply (norm_add_le ..).trans
    simp only [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact add_le_add (mul_le_mul second entry (norm_nonneg _) (by positivity))
      (mul_le_mul (by linarith only [first]) hy.2 (norm_nonneg _) (by positivity))
  have restrict (y) : (∫ s in I, f (y,s)) = ∫ s, f (y,s) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs => by
      have z : deriv (deriv (h y)) s = 0 :=
        deriv_of_notMem_tsupport fun z => hs (sub y (tsupport_deriv_subset z))
      simp [f,z])
  change Integrable (fun y => ∫ s, f (y,s)) β
  simp_rw [← restrict]
  refine (il.const_mul (volume.real I)).mono' (mf.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have intF : IntegrableOn (fun s => f (y,s)) I := by
    letI : IsFiniteMeasure (volume.restrict I) := ⟨by simpa using finite.lt_top⟩
    apply Integrable.of_bound ((mf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) (L y)
    filter_upwards [ae_restrict_mem mi] with s hs
    change ‖‖deriv (deriv (h y)) s‖‖ ≤ L y
    rw [norm_norm]
    exact bound y s hs
  simpa only [setIntegral_const,smul_eq_mul] using
    setIntegral_mono_on intF (integrableOn_const finite) mi (bound y)

end AFEquality.Extrusion.PolarPair
