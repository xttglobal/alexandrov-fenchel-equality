/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ConjugateHessianDisintegrationLabels

/-! The horizontal Hessian tested on the full primal chart. -/

noncomputable section
namespace AFEquality.ConjugateHessianDisintegration.Source
open Set Metric Filter MeasureTheory Matrix Extrusion WallEdge NullExtremeInterior
open scoped Topology ENNReal
variable {Ω : Set (Space 3)} {f : Space 3 → ℝ} {P : ChordPatch Ω f} (S : Source P)

def ω : Space 2 → Space 2 := S.Y.indicator P.w
def X (z : Space 2 × ℝ) := chartPoint S.ω z.1 z.2
def chartMeasure := S.β.prod (volume.restrict S.I)
def C (z : Space 2 × ℝ) := PolarPair.cofactor (S.E₀ z.1+z.2 • S.E₁ z.1)

instance : IsFiniteMeasure (volume.restrict S.I) := by unfold I; infer_instance
instance : IsFiniteMeasure S.chartMeasure := by unfold chartMeasure; infer_instance

theorem ω_measurable : Measurable S.ω := by
  apply measurable_of_restrict_of_restrict_compl (s:=S.Y) isOpen_ball.measurableSet
  · have agree : S.Y.restrict S.ω = S.Y.restrict P.w := by ext y; simp [ω,y.property]
    rw [agree]
    exact (P.continuous_w S.base_inside).restrict.measurable
  · have zero : S.Yᶜ.restrict S.ω=0 := by
      funext y
      exact indicator_of_notMem (show (y : Space 2) ∉ S.Y from y.property) P.w
    rw [zero]
    exact measurable_const

theorem X_measurable : Measurable S.X := by
  let p : Space 2 × ℝ → Space 2 := Prod.fst
  let t : Space 2 × ℝ → ℝ := Prod.snd
  have mp : Measurable p := measurable_fst
  have mt : Measurable t := measurable_snd
  have scaled : Measurable (fun z : Space 2 × ℝ => z.2 • S.ω z.1) :=
    mt.fun_smul (S.ω_measurable.comp mp)
  have coord : Measurable (fun z : Space 2 × ℝ => (z.1+z.2 • S.ω z.1,z.2)) :=
    (mp.fun_add scaled).prodMk mt
  change Measurable ((fun u : Space 2 × ℝ => atHeight u.1 u.2) ∘
    (fun z : Space 2 × ℝ => (z.1+z.2 • S.ω z.1,z.2)))
  exact continuous_atHeight.measurable.comp coord

theorem X_physical {y : Space 2} (hy : y ∈ S.Y) (s : ℝ) : S.X (y,s)=chartPoint P.w y s := by
  simp [X,chartPoint,ω,hy]

private theorem section_mem (x : Space 2) (s : ℝ) :
    atHeight x s ∈ S.N ↔ s ∈ S.I ∧ x ∈ (fun y => y+s • P.w y) '' S.Y := by
  constructor
  · rintro ⟨⟨y,t⟩,⟨hy,ht⟩,e⟩
    have time := congrArg (fun z : Space 3 => z 2) e
    change (chartPoint P.w y t) 2=(atHeight x s) 2 at time
    simp only [chartPoint,height_atHeight] at time
    subst t
    exact ⟨ht,y,hy,by simpa [chartPoint] using congrArg horizontal e⟩
  · rintro ⟨hs,y,hy,rfl⟩
    exact ⟨(y,s),⟨hy,hs⟩,rfl⟩

theorem C_integrable (a b : Fin 2) : Integrable (fun z => S.C z a b) S.chartMeasure := by
  have first (i j : Fin 2) := (S.E₀_integrable i j).comp_fst (volume.restrict S.I)
  have time : Integrable (fun s : ℝ => s) (volume.restrict S.I) :=
    (continuous_id.continuousOn.integrableOn_compact (μ:=volume) (isCompact_Icc (a := -S.radius) (b := S.radius))).mono_set Ioo_subset_Icc_self
  have sec (i j : Fin 2) := (S.E₁_integrable i j).mul_prod time
  have all (i j : Fin 2) : Integrable (fun z : Space 2 × ℝ => S.E₀ z.1 i j+z.2*S.E₁ z.1 i j) S.chartMeasure := by
    simpa only [chartMeasure,mul_comm] using (first i j).fun_add (sec i j)
  fin_cases a <;> fin_cases b <;> first | exact all _ _ | exact (all _ _).neg

private theorem slice_dist (s : ℝ) : IsHessianOn (WallLeaf.planarHessian (S.V s) 0 (S.primal s))
    (fun y => f (atHeight y s)) ((fun y => atHeight y s) ⁻¹' S.N) := by
  intro a b ζ test
  by_cases hs : s ∈ S.I
  · have hsc := Ioo_subset_Icc_self hs
    have sub : ((fun y => atHeight y s) ⁻¹' S.N) ⊆ interior (S.V s).region := by
      intro x hx
      rw [S.interior_primal s hsc]
      obtain ⟨y,hy,rfl⟩ := ((S.section_mem _ _).mp hx).2
      exact (S.transport _ hsc y hy).1
    have H := WallLeaf.planarHessian_distribution (S.V s) 0 (S.primal s) a b ζ
      ⟨test.1,test.2.1,test.2.2.trans sub⟩
    rwa [S.primal_eq _ hsc,S.slice_eq _ hsc] at H
  · have zero : ζ=0 := by
      funext x
      exact image_eq_zero_of_notMem_tsupport (fun h => hs ((S.section_mem _ _).mp (test.2.2 h)).1)
    have dz (i : Fin 2) : partialD i (0 : Space 2 → ℝ)=0 := by funext y; simp [partialD]
    rw [zero,dz,dz]
    simp

private theorem slice_action (s : ℝ) (hs : s ∈ S.I) (a b : Fin 2) {ζ : Space 3 → ℝ}
    (ct : Continuous ζ) (cs : HasCompactSupport ζ) (support : tsupport ζ ⊆ S.N) :
    (∫ᵛ y, ζ (atHeight y s) ∂•(WallLeaf.planarHessian (S.V s) 0 (S.primal s) a b)) =
      ∫ y, ζ (S.X (y,s))*S.C (y,s) a b ∂S.β := by
  let D := (fun y => atHeight y s) ⁻¹' S.N
  have hc (t : ℝ) (ht : t ∈ ({s,-S.radius,S.radius} : Set ℝ)) : t ∈ Icc (-S.radius) S.radius := by
    rcases ht with rfl | rfl | ht
    · exact Ioo_subset_Icc_self hs
    · exact ⟨le_rfl,by linarith [S.pos]⟩
    · rw [mem_singleton_iff.mp ht]; exact ⟨by linarith [S.pos],le_rfl⟩
  have mD : MeasurableSet D := S.open_N.measurableSet.preimage
    (continuous_atHeight.comp (continuous_id.prodMk continuous_const)).measurable
  have inc : D ⊆ interior S.K := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := ((S.section_mem _ _).mp hy).2
    exact (S.transport s (Ioo_subset_Icc_self hs) z hz).1
  let T (y : Space 2) := y+s • S.ω y
  have te (y : Space 2) (hy : y ∈ S.Y) : T y=y+s • P.w y := by simp [T,ω,hy]
  obtain ⟨B,bound⟩ := cs.exists_bound_of_continuous ct
  exact localized_slice_test S.F (S.V s) S.W 0 0 P.w isOpen_ball (S.base.trans interior_subset)
    S.pos s (fun t ht y hy => ⟨interior_subset (S.transport t (hc t ht) y hy).1,(S.transport t (hc t ht) y hy).2⟩)
    S.dual (S.primal s) mD ((S.interior_primal _ (Ioo_subset_Icc_self hs)).symm ▸ inc) inc
    (fun _ _ => (S.primal_eq s (Ioo_subset_Icc_self hs)) ▸ EventuallyEq.rfl)
    (fun y hy => ((S.section_mem _ _).mp hy).2) T (measurable_id.add (S.ω_measurable.const_smul s)) te
    a b ⟨ct.measurable.comp (continuous_atHeight.comp (continuous_id.prodMk continuous_const)).measurable,
      B,fun y => bound _⟩ (fun _ h => image_eq_zero_of_notMem_tsupport (fun z => h (support z)))

theorem horizontal_test (op : IsOpen Ω) (cv : ConvexOn ℝ Ω f) (H : Tensor 3) (hess : IsHessianOn H f P.O)
    (a b : Fin 2) {ζ : Space 3 → ℝ} (test : TestOn S.N ζ) :
    (∫ᵛ x, ζ x ∂•(H a.castSucc b.castSucc)) = ∫ z, ζ (S.X z)*S.C z a b ∂S.chartMeasure := by
  have bounded := test.2.1.exists_bound_of_continuous test.1.continuous
  have int : Integrable (fun z => ζ (S.X z)*S.C z a b) S.chartMeasure := by
    simpa only [mul_comm,Function.comp_apply] using (S.C_integrable a b).mul_bdd
      (test.1.continuous.measurable.comp S.X_measurable).aestronglyMeasurable (ae_of_all _ fun z => bounded.choose_spec _)
  have hh : IsHessianOn H f S.N := fun i j ζ tz => hess i j ζ ⟨tz.1,tz.2.1,tz.2.2.trans S.N_inside⟩
  rw [horizontal_action S.open_N ((cv.continuousOn op).mono (S.N_inside.trans P.inside)) hh _ S.slice_dist a b test]
  rw [show S.chartMeasure=S.β.prod (volume.restrict S.I) by rfl,integral_prod_symm _ int]
  rw [← integral_indicator (show MeasurableSet S.I from isOpen_Ioo.measurableSet)]
  apply integral_congr_ae (ae_of_all _ ?_)
  intro s
  by_cases hs : s ∈ S.I
  · rw [indicator_of_mem hs]
    exact S.slice_action s hs a b test.1.continuous test.2.1 test.2.2
  · rw [indicator_of_notMem hs]
    have zero (y : Space 2) : ζ (atHeight y s)=0 := image_eq_zero_of_notMem_tsupport
      (fun h => hs ((S.section_mem _ _).mp (test.2.2 h)).1)
    simp only [zero,VectorMeasure.integral_zero]

end AFEquality.ConjugateHessianDisintegration.Source
