/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallEdgeTensor
import AFEquality.MixedHessianFlux
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Removal of a point for weak divergence of a signed matrix measure. -/

noncomputable section
namespace AFEquality.WallEdge
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
variable {n : ℕ}

private theorem cutoff_family (c : Space n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∃ χ : Space n → ℝ,
      ContDiff ℝ ∞ χ ∧ χ =ᶠ[𝓝 c] 1 ∧ tsupport χ ⊆ ball c r ∧
      (∀ x, ‖χ x‖ ≤ 1) ∧ ∀ x j, ‖partialD j χ x‖ ≤ C/r := by
  let ζ : ContDiffBump (0 : Space n) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  obtain ⟨C,hC⟩ := (ζ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((ζ.contDiff : ContDiff ℝ ∞ _).continuous_fderiv (by decide))
  refine ⟨C, (norm_nonneg _).trans (hC 0), ?_⟩
  intro r hr
  let g (x : Space n) := r⁻¹ • (x-c)
  have dg (x) : HasFDerivAt g (r⁻¹ • ContinuousLinearMap.id ℝ (Space n)) x :=
    ((hasFDerivAt_id x).sub_const c).const_smul r⁻¹
  have gnorm (x) : ‖g x‖ = dist x c / r := by
    simp [g, norm_smul, abs_of_pos hr, dist_eq_norm, div_eq_inv_mul]
  refine ⟨fun x => ζ (g x), ζ.contDiff.comp (by dsimp [g]; fun_prop), ?_, ?_,
    fun x => by rw [Real.norm_eq_abs,abs_of_nonneg ζ.nonneg]; exact ζ.le_one, ?_⟩
  · have t : Tendsto g (𝓝 c) (𝓝 0) := by simpa [g] using (dg c).continuousAt.tendsto
    exact (ζ.eventuallyEq_one_of_mem_ball (mem_ball_self ζ.rIn_pos)).comp_tendsto t
  · refine (closure_minimal (t := closedBall c (r/2)) ?_ isClosed_closedBall).trans
      (closedBall_subset_ball (by linarith))
    intro x hx
    have h : g x ∈ Function.support (ζ : Space n → ℝ) := hx
    rw [ζ.support_eq,mem_ball_zero_iff,gnorm] at h
    exact mem_closedBall.mpr (by change dist x c / r < 1/2 at h; linarith [(div_lt_iff₀ hr).mp h])
  · intro x j
    have d := ((ζ.contDiff : ContDiff ℝ ∞ _).differentiable (by decide) (g x)).hasFDerivAt.comp x (dg x)
    change ‖fderiv ℝ ((ζ : Space n → ℝ) ∘ g) x (axis j)‖ ≤ _
    rw [d.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    rw [div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hr.le)
    exact ((fderiv ℝ (ζ : Space n → ℝ) (g x)).le_opNorm (axis j)).trans
      (by simpa [axis, EuclideanSpace.norm_single] using hC (g x))

/-- If each component variation is sublinear in the ball radius, the point
has no distributional divergence defect. The conclusion holds at every
smoothness order from one onward, including the chart's C¹ test convention. -/
theorem remove_point {k : ℕ∞ω} (hk : 1 ≤ k) (hkinf : k ≤ ∞) {T : Tensor n} {O : Set (Space n)} (c : Space n)
    (small : ∀ i j, Tendsto (fun r : ℝ => (T i j).variation.real (ball c r) / r)
      (𝓝[>] 0) (𝓝 0))
    (punctured : ∀ i f, ContDiff ℝ k f → HasCompactSupport f → tsupport f ⊆ O \ {c} →
      action T i f = 0) :
    ∀ i f, ContDiff ℝ k f → HasCompactSupport f → tsupport f ⊆ O → action T i f = 0 := by
  intro i f smooth compact inside
  obtain ⟨C,hC,cut⟩ := cutoff_family c
  obtain ⟨A,hA⟩ := compact.exists_bound_of_continuous smooth.continuous
  have kn : k ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞ω) < 1) hk)
  obtain ⟨B,hB⟩ := (compact.fderiv ℝ).exists_bound_of_continuous (smooth.continuous_fderiv kn)
  have near (r : ℝ) (hr : 0 < r) :
      ‖action T i f‖ ≤ ∑ j, ((B*r+A*C) * ‖(ContinuousLinearMap.lsmul ℝ ℝ :
        ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖) * ((T i j).variation.real (ball c r)/r) := by
    obtain ⟨χ,dχ,atc,suppχ,bχ,gradχ⟩ := cut r hr
    let q := χ * f
    have dq : ContDiff ℝ k q := (dχ.of_le hkinf).mul smooth
    have df := smooth.differentiable kn
    have cq : HasCompactSupport q := compact.mul_left
    have suppq : tsupport q ⊆ tsupport f := tsupport_mul_subset_right
    have dz := punctured i (f-q) (smooth.sub dq) (compact.sub cq) (by
      intro x hx
      refine ⟨inside ?_,?_⟩
      · by_contra outside
        have e := notMem_tsupport_iff_eventuallyEq.mp outside
        apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
        filter_upwards [e] with y hy
        change f y = 0 at hy
        simp [q,hy]
      · rintro rfl
        apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
        filter_upwards [atc] with y hy
        change χ y = 1 at hy
        simp [q,hy])
    have eq : action T i f = action T i q := by
      apply sub_eq_zero.mp
      rw [← dz, action, action, action, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      letI := variation_finite (T i j)
      have intg {v : Space n → ℝ} (dv : ContDiff ℝ k v) (cv : HasCompactSupport v) :
          (T i j).Integrable (partialD j v) :=
        ((dv.continuous_fderiv kn).clm_apply continuous_const).integrable_of_hasCompactSupport
          (cv.fderiv_apply ℝ _)
      rw [← VectorMeasure.integral_fun_sub (intg smooth compact) (intg dq cq)]
      congr 1
      funext x
      simp [partialD, fderiv_sub (df x) (dq.differentiable kn x)]
    rw [eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have localize := VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ := T i j) (B := ContinuousLinearMap.lsmul ℝ ℝ) isOpen_ball.measurableSet
      (f := partialD j q) (fun x hx => by
        rw [partialD, fderiv_of_notMem_tsupport]
        · rfl
        · exact fun h => hx (suppχ (tsupport_mul_subset_left h)))
    rw [← localize]
    letI := variation_finite (T i j)
    have bd (x : Space n) : ‖partialD j q x‖ ≤ B+A*(C/r) := by
      have bf := (fderiv ℝ f x).le_opNorm (axis j)
      simp [axis,EuclideanSpace.norm_single] at bf
      have bdf : ‖partialD j f x‖ ≤ B := bf.trans (hB x)
      have dχx := dχ.differentiable (by decide) x
      change ‖fderiv ℝ (χ*f) x (axis j)‖ ≤ _
      rw [fderiv_mul dχx (df x)]
      simp only [add_apply,smul_apply,smul_eq_mul]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul]
      exact add_le_add ((mul_le_mul (bχ x) bdf (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
        (mul_le_mul (hA x) (gradχ x j) (norm_nonneg _) ((norm_nonneg _).trans (hA x)))
    refine (VectorMeasure.norm_setIntegral_le_of_norm_le_const (fun x _ => bd x)).trans_eq ?_
    field_simp <;> ring
  have lim : Tendsto (fun r : ℝ => ∑ j, ((B*r+A*C) * ‖(ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖) * ((T i j).variation.real (ball c r)/r))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ =>
      ((((tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).add
        (tendsto_const_nhds (x := A*C))).mul
        (tendsto_const_nhds (x := ‖(ContinuousLinearMap.lsmul ℝ ℝ :
          ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖))).mul (small i j)))
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds lim
    (by filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with r hr using near r hr))

/-- The point-removal theorem with the C¹ column tests used for mixed
Hessians and subgradient cuts. -/
theorem column_remove_point {O : Set (Space n)} (c : Space n)
    (S : Space n → Space n → SignedMeasure (Space n))
    (small : ∀ i j : Fin n, Tendsto (fun r : ℝ =>
      (S (axis j) (axis i)).variation.real (ball c r) / r) (𝓝[>] 0) (𝓝 0))
    (punctured : Extrusion.MixedChartWindow.ColumnDivergenceFree (O \ {c}) S) :
    Extrusion.MixedChartWindow.ColumnDivergenceFree O S := by
  let T : Tensor n := fun i j => S (axis j) (axis i)
  have result := remove_point (k := 1) le_rfl (by decide) (T := T) c small
    (fun i f hf hc hs => punctured f hf hc hs i)
  exact fun f hf hc hs i => result i f hf hc hs

end AFEquality.WallEdge
