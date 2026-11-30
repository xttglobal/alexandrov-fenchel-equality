/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BlockProjectionContinuity

/-! Closedness of linearity on the support under weak limits with spanning support. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set Filter MeasureTheory Metric
open scoped Topology RealInnerProductSpace
variable {n : ℕ}

private theorem zero_on_support_limit {μj : ℕ → FiniteMeasure (Sphere n)} {μ : FiniteMeasure (Sphere n)}
    {fj : ℕ → C(Sphere n,ℝ)} {f : C(Sphere n,ℝ)}
    (hm : Tendsto μj atTop (𝓝 μ)) (hf : Tendsto fj atTop (𝓝 f))
    (hz : ∀ j u, u ∈ (μj j : Measure (Sphere n)).support → fj j u = 0) :
    ∀ u ∈ (μ : Measure (Sphere n)).support, f u = 0 := by
  have h := sphere_integral_joint_limit (hf.mul hf) hm
  have e (j : ℕ) : (∫ u, (fj j * fj j) u ∂(μj j)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Measure.support_mem_ae (μ:=(μj j : Measure (Sphere n)))] with u hu
    simp only [ContinuousMap.mul_apply,hz j u hu,mul_zero,Pi.zero_apply]
  have z : (∫ u, (f*f) u ∂μ) = 0 := tendsto_nhds_unique (h.congr e) tendsto_const_nhds
  have ae := (integral_eq_zero_iff_of_nonneg (fun u => mul_self_nonneg (f u))
    ((f*f).continuous.integrable_of_hasCompactSupport (μ:=(μ : Measure (Sphere n))) (HasCompactSupport.of_compactSpace _))).mp z
  exact Measure.support_subset_of_isClosed (μ:=(μ : Measure (Sphere n))) (isClosed_eq f.continuous continuous_const)
    (ae.mono fun u hu => mul_self_eq_zero.mp hu)

private theorem eq_zero_of_spanning_support (μ : Measure (Sphere n)) (span : spanningSpherical μ)
    (w : Space n) (orth : ∀ u ∈ μ.support, ⟪u.val,w⟫ = 0) : w = 0 := by
  let H := LinearMap.ker (innerSL ℝ w).toLinearMap
  have le : Submodule.span ℝ (((↑) : Sphere n → Space n) '' μ.support) ≤ H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    exact (real_inner_comm _ _).trans (orth u hu)
  rw [span] at le
  exact inner_self_eq_zero.mp (show w ∈ H from le Submodule.mem_top)

/-- If uniformly convergent functions are linear on the supports of weakly convergent
finite measures, their limit is linear on the support provided that support spans. -/
theorem linear_on_support_of_limit {μj : ℕ → FiniteMeasure (Sphere n)} {μ : FiniteMeasure (Sphere n)}
    {fj : ℕ → C(Sphere n,ℝ)} {f : C(Sphere n,ℝ)}
    (hm : Tendsto μj atTop (𝓝 μ)) (hf : Tendsto fj atTop (𝓝 f)) (span : spanningSpherical (μ : Measure (Sphere n)))
    (lin : ∀ j, ∃ v : Space n, ∀ u ∈ (μj j : Measure (Sphere n)).support, fj j u = ⟪u.val,v⟫) :
    ∃ v : Space n, ∀ u ∈ (μ : Measure (Sphere n)).support, f u = ⟪u.val,v⟫ := by
  choose v hv using lin
  let a (j : ℕ) := (1+‖v j‖)⁻¹
  let w (j : ℕ) := a j • v j
  have pos (j : ℕ) : 0 < a j := inv_pos.mpr (by positivity)
  have iden (j : ℕ) : a j + ‖w j‖ = 1 := by
    rw [show ‖w j‖ = a j * ‖v j‖ from (norm_smul ..).trans (by rw [Real.norm_eq_abs,abs_of_pos (pos j)])]
    change (1+‖v j‖)⁻¹+(1+‖v j‖)⁻¹ * ‖v j‖ = 1
    field_simp
  have bound (j : ℕ) : (a j,w j) ∈ Icc (0:ℝ) 1 ×ˢ closedBall (0:Space n) 1 := by
    have p := pos j
    have e := iden j
    exact ⟨⟨p.le,by linarith [norm_nonneg (w j)]⟩,mem_closedBall_zero_iff.mpr (by linarith)⟩
  obtain ⟨⟨b,z⟩,_,k,mono,cv⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:Space n) 1)).tendsto_subseq bound
  have cb : Tendsto (fun j => a (k j)) atTop (𝓝 b) := cv.fst_nhds
  have cz : Tendsto (fun j => w (k j)) atTop (𝓝 z) := cv.snd_nhds
  have limId : b + ‖z‖ = 1 :=
    tendsto_nhds_unique ((cb.add cz.norm).congr (fun j => iden (k j))) tendsto_const_nhds
  have diff : Tendsto (fun j => a (k j) • fj (k j) - sphereLinear n (w (k j))) atTop
      (𝓝 (b • f - sphereLinear n z)) :=
    (cb.smul (hf.comp mono.tendsto_atTop)).sub (((sphereLinear n).continuous.tendsto z).comp cz)
  have vanish := zero_on_support_limit (μj:=fun j => μj (k j)) (hm.comp mono.tendsto_atTop) diff (by
    intro j u hu
    change a (k j) * fj (k j) u - ⟪u.val,a (k j) • v (k j)⟫ = 0
    rw [hv _ _ hu,real_inner_smul_right,sub_self])
  have val (u) (hu : u ∈ (μ : Measure (Sphere n)).support) : b * f u = ⟪u.val,z⟫ :=
    sub_eq_zero.mp (vanish u hu)
  have nz : b ≠ 0 := by
    intro h
    have zz := eq_zero_of_spanning_support (μ : Measure (Sphere n)) span z (fun u hu => by simpa [h] using (val u hu).symm)
    simp [h,zz] at limId
  refine ⟨b⁻¹ • z,fun u hu => ?_⟩
  rw [real_inner_smul_right,← val u hu,← mul_assoc,inv_mul_cancel₀ nz,one_mul]

/-- The final limit in the rough-block reduction, for the mixed area
supports of a Hausdorff-convergent reference tuple with a critical
limit. -/
theorem critical_linear_on_support_of_limit {k : ℕ} {Cs : ℕ → Fin k → Body (k+2)}
    {C : Fin k → Body (k+2)} (hC : Tendsto Cs atTop (𝓝 C)) (hc : CriticalCollection C)
    {fj : ℕ → C(Sphere (k+2),ℝ)} {f : C(Sphere (k+2),ℝ)} (hf : Tendsto fj atTop (𝓝 f))
    (lin : ∀ j, ∃ v : Space (k+2), ∀ u ∈
      (mixedAreaMeasure (Fin.cons (ballBody _) (Cs j)) : Measure (Sphere (k+2))).support, fj j u = ⟪u.val,v⟫) :
    ∃ v : Space (k+2), ∀ u ∈ (mixedAreaMeasure (Fin.cons (ballBody _) C) : Measure (Sphere (k+2))).support,
      f u = ⟪u.val,v⟫ := by
  apply linear_on_support_of_limit _ hf (critical_ball_support_spans C hc) lin
  apply ((continuous_mixedArea_family mixedAreaMeasure mixedAreaMeasure_represents).tendsto _).comp
  apply tendsto_pi_nhds.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact tendsto_const_nhds
  · simpa only [Fin.cons_succ] using tendsto_pi_nhds.mp hC j

end AFEquality.SubspaceProduct
