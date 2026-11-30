/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallLeafPlanar
import AFEquality.WallEdgeTensor
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A divergence-free tensor has zero normal traction measure on a line.
This identifies the full normal row on a common chord even when the
tangential line measure is singular. -/

noncomputable section
namespace AFEquality.Extrusion.WallCut
open Set MeasureTheory Metric Filter WallEdge MixedChartWindow
open scoped Topology ContDiff

private theorem escaping_compact {g : ℝ → ℝ} (hg : HasCompactSupport g) {t : ℝ} (ht : t ≠ 0) :
    ∀ᶠ r : ℝ in atTop, g (r*t) = 0 := by
  have eq := hasCompactSupport_iff_eventuallyEq.mp hg
  rw [Filter.coclosedCompact_eq_cocompact] at eq
  rcases lt_or_gt_of_ne ht with hn|hp
  · exact (tendsto_id.atTop_mul_const_of_neg hn).eventually (eq.filter_mono atBot_le_cocompact)
  · exact (tendsto_id.atTop_mul_const hp).eventually (eq.filter_mono atTop_le_cocompact)

/-- The component with one prescribed coordinate normal vanishes on its
level hyperplane, as a signed measure on the open test domain. -/
theorem normal_on_seam {n : ℕ} {O : Set (Space n)} (op : IsOpen O)
    (T : Space n → Space n → SignedMeasure (Space n)) (div : ColumnDivergenceFree O T)
    (i b : Fin n) (c : ℝ) :
    ((T (axis i) (axis b)).restrict {x | x i = c}).restrict O = 0 := by
  classical
  apply WallLeaf.restrict_zero_of_tests _ op
  intro f sf cf supp
  let E := {x : Space n | x i = c}
  let l := EuclideanSpace.proj (𝕜 := ℝ) i
  have mE : MeasurableSet E := isClosed_eq l.continuous continuous_const |>.measurableSet
  let χ : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let g (s : ℝ) := s * χ s
  have sg : ContDiff ℝ ∞ g := contDiff_id.mul χ.contDiff
  have cg : HasCompactSupport g := χ.hasCompactSupport.mul_left
  have cg' : HasCompactSupport (deriv g) := cg.deriv
  have at0 : g =ᶠ[𝓝 0] id := (χ.eventuallyEq_one_of_mem_ball (mem_ball_self χ.rIn_pos)).mono
    (fun z hz => by simp [g,hz])
  have dg0 : deriv g 0 = 1 := by rw [at0.deriv_eq,deriv_id]
  let t (x : Space n) := l x-c
  let F (r : ℝ) (x : Space n) := (r⁻¹ * g (r*t x)) * f x
  have sF (r : ℝ) : ContDiff ℝ ∞ (F r) :=
    (contDiff_const.mul (sg.comp (contDiff_const.mul (l.contDiff.sub contDiff_const)))).mul sf
  have coord (j : Fin n) : l (axis j) = if j=i then 1 else 0 := by
    simp [l,axis,eq_comm]
  have der {r : ℝ} (hr : r ≠ 0) (x : Space n) (j : Fin n) :
      partialD j (F r) x = (r⁻¹*g (r*t x))*partialD j f x +
        f x*(deriv g (r*t x)*l (axis j)) := by
    have dt : HasFDerivAt t l x := l.hasFDerivAt.sub_const c
    have dr := ((sg.differentiable (by decide)) (r*t x)).hasDerivAt.comp_hasFDerivAt x (dt.const_smul r)
    have d := ((dr.const_smul r⁻¹).mul ((sf.differentiable (by decide)) x).hasFDerivAt).fderiv
    change fderiv ℝ (F r) x (axis j) = _
    change fderiv ℝ (F r) x = _ at d
    rw [d]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,Pi.smul_apply,Function.comp_apply,smul_eq_mul,partialD]
    field_simp
  have lim (j : Fin n) :
      Tendsto (fun r : ℝ => ∫ᵛ x, partialD j (F r) x ∂•(T (axis j) (axis b))) atTop
        (𝓝 (∫ᵛ x, E.indicator (fun y => f y*l (axis j)) x ∂•(T (axis j) (axis b)))) := by
    letI := variation_finite (T (axis j) (axis b))
    obtain ⟨A,hA⟩ := cg.exists_bound_of_continuous sg.continuous
    obtain ⟨B,hB⟩ := cg'.exists_bound_of_continuous (sg.continuous_deriv (by decide))
    obtain ⟨D,hD⟩ := cf.exists_bound_of_continuous sf.continuous
    have test : TestOn O f := ⟨sf,cf,supp⟩
    obtain ⟨H,hH⟩ := (test.partialD j).2.1.exists_bound_of_continuous (test.partialD j).1.continuous
    apply VectorMeasure.tendsto_integral_filter_of_norm_le_const
    · exact Eventually.of_forall fun r => ((((sF r).continuous_fderiv (by decide)).clm_apply
        continuous_const) : Continuous (partialD j (F r))).aestronglyMeasurable
    · refine ⟨A*H+D*(B*‖l (axis j)‖),?_⟩
      filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
      refine ae_of_all _ fun x => ?_
      have rp : 0 < r := zero_lt_one.trans_le hr
      have ri : ‖r⁻¹‖ ≤ 1 := by simp [Real.norm_eq_abs,abs_of_pos rp,inv_le_one_of_one_le₀ hr]
      rw [der rp.ne']
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · simp only [norm_mul]
        exact mul_le_mul ((mul_le_mul ri (hA _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
          (hH _) (norm_nonneg _) ((norm_nonneg _).trans (hA 0))
      · simp only [norm_mul]
        exact mul_le_mul (hD _) (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans (hD x))
    · refine ae_of_all _ fun x => ?_
      apply tendsto_const_nhds.congr'
      by_cases hx : x ∈ E
      · have z : t x = 0 := sub_eq_zero.mpr hx
        filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
        simp [der hr.ne',z,g,dg0,indicator_of_mem hx]
      · have nz : t x ≠ 0 := sub_ne_zero.mpr hx
        filter_upwards [eventually_gt_atTop (0:ℝ),escaping_compact cg nz,escaping_compact cg' nz]
          with r hr z dz
        simp [der hr.ne',z,dz,indicator_of_notMem hx]
  have h := tendsto_finsetSum Finset.univ (fun j _ => lim j)
  have zero (r : ℝ) : (∑ j, ∫ᵛ x, partialD j (F r) x ∂•(T (axis j) (axis b))) = 0 :=
    div _ ((sF r).of_le (by decide)) cf.mul_left (tsupport_mul_subset_right.trans supp) b
  have value := tendsto_nhds_unique h (tendsto_const_nhds.congr (fun r => (zero r).symm))
  simp_rw [VectorMeasure.integral_indicator mE,coord] at value
  rw [Finset.sum_eq_single i] at value
  · simpa [E] using value
  · intro j _ ne; simp [ne]
  · simp

abbrev upper : Set (Space 2) := {x | 0 < x 1}
abbrev seam : Set (Space 2) := {x | x 1 = 0}
abbrev lower : Set (Space 2) := {x | x 1 < 0}

private theorem reduce_upper (μ : SignedMeasure (Space 2)) {P : Set (Space 2)}
    (mp : MeasurableSet P) (off : (μ.restrict lower).restrict P = 0)
    (line : (μ.restrict seam).restrict P = 0) :
    μ.restrict P = (μ.restrict upper).restrict P := by
  let t := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have mu : MeasurableSet upper := measurableSet_lt measurable_const t.continuous.measurable
  have ml : MeasurableSet lower := measurableSet_lt t.continuous.measurable measurable_const
  have ms : MeasurableSet seam := (isClosed_eq t.continuous continuous_const).measurableSet
  have split : upperᶜ = lower ∪ seam := by
    ext x
    change (¬ 0 < x 1) ↔ x 1 < 0 ∨ x 1 = 0
    exact not_lt.trans le_iff_lt_or_eq
  have dis : Disjoint lower seam := disjoint_left.mpr fun x hx eq => (show x 1 < 0 from hx).ne eq
  have decomposition := μ.restrict_add_restrict_compl mu
  rw [split,μ.restrict_union dis ml ms] at decomposition
  have eq := congrArg (fun ν : SignedMeasure (Space 2) => ν.restrict P) decomposition
  simpa only [VectorMeasure.restrict_add,off,line,add_zero] using eq.symm

/-- A common chord can carry an arbitrary tangential part of the vessel.
Only its normal column is needed. On that column the divergence of the
vessel supplies the normal-row tests of the open-side cofactor. -/
theorem common_normal_tests {P : Set (Space 2)} (op : IsOpen P)
    (T : Space 2 → Space 2 → SignedMeasure (Space 2))
    (symm : ∀ v w, T v w = T w v) (div : ColumnDivergenceFree P T)
    (H : Tensor 2) {k : ℝ} (hk : k ≠ 0)
    (absent : ∀ j : Fin 2, ((T (axis j) (axis 1)).restrict lower).restrict P = 0)
    (leaf : ∀ j : Fin 2, ((T (axis j) (axis 1)).restrict upper).restrict P =
      k • (((cofactor H) 1 j).restrict upper).restrict P)
    (f : Space 2 → ℝ) (test : TestOn P f) :
    action (restrict (cofactor H) upper) 1 f = 0 := by
  have traction (j : Fin 2) : ((T (axis j) (axis 1)).restrict seam).restrict P = 0 := by
    rw [symm]; exact normal_on_seam op T div 1 j 0
  have loc (j : Fin 2) (μ : SignedMeasure (Space 2)) :
      (∫ᵛ x, partialD j f x ∂•μ.restrict P) = ∫ᵛ x, partialD j f x ∂•μ :=
    VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero op.measurableSet
      (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx ((test.partialD j).2.2 h)))
  have term (j : Fin 2) : (∫ᵛ x, partialD j f x ∂•(T (axis j) (axis 1))) =
      k*(∫ᵛ x, partialD j f x ∂•(restrict (cofactor H) upper 1 j)) := by
    rw [← loc j (T _ _),← loc j (restrict _ _ _ _),reduce_upper _ op.measurableSet (absent j) (traction j),
      leaf,VectorMeasure.integral_smul_vectorMeasure]; rfl
  have z := div f (test.1.of_le (by decide)) test.2.1 test.2.2 1
  change (∑ j, ∫ᵛ x, partialD j f x ∂•(T (axis j) (axis 1))) = 0 at z
  simp_rw [term,← Finset.mul_sum] at z
  exact (mul_eq_zero.mp z).resolve_left hk

end AFEquality.Extrusion.WallCut
