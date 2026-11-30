/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SheetAxialCoefficient
import AFEquality.ChartCompactTestBounds
import AFEquality.ScalarDensityIntegral

/-! The cylindrical limiting test for the compact-slope flux equation.
Only the axial column error survives in the divergence identity. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set Filter MeasureTheory
open scoped Topology
variable (W : MixedChartWindow 3) (i : Fin 4)

private theorem cons_fixed_limit (B : ℕ → Fin 2 → W.Entry) (b : Fin 2 → W.Entry)
    (lim : ∀ j, TendstoLocallyUniformlyOn (fun n => (B n j).val) (b j).val atTop W.domain)
    (f : W.Entry) (k : Fin 3) :
    TendstoLocallyUniformlyOn (fun n => ((Fin.cons f (B n) : Fin 3 → W.Entry) k).val) ((Fin.cons f b : Fin 3 → W.Entry) k).val atTop W.domain := by
  refine Fin.cases ?_ (fun j => lim j) k
  apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε ep
  exact Eventually.of_forall fun n x hx => by simpa using ep

/-- Integrating a test against the limit transverse diagonal gives zero
whenever the compact slope cuts contain its support and the cylindrical
test field isolates the transverse direction there. -/
theorem limit_diagonal_test_of_cut_flux (B : ℕ → Fin 2 → W.Entry) (b : Fin 2 → W.Entry)
    (lim : ∀ j, TendstoLocallyUniformlyOn (fun n => (B n j).val) (b j).val atTop W.domain)
    (zero : W.mass i (Fin.cons (W.rankOneQuadratic (coordinateAxis 0)) b)=0)
    {D : Set (Space 3)} (di : D⊆interior W.region) (E : ℕ → Set (Space 3)) (ms : ∀ n, MeasurableSet (E n))
    (div : ∀ n, ColumnDivergenceFree D (cutTensor (fun u v => W.mixedHessianTensor i (B n) u v) (E n)))
    {g V : Space 3 → ℝ} (cg : Continuous g) (sg : tsupport g ⊆ D) (nn : ∀ x, 0≤g x)
    (covers : ∀ n, tsupport g ⊆ E n) (smooth : ContDiff ℝ 1 V) (compact : HasCompactSupport V) (sv : tsupport V⊆D)
    (middle : ∀ n x, x∈E n → fderiv ℝ V x (coordinateAxis 1)=0)
    (lower : ∀ n x, x∈E n → g x≤fderiv ℝ V x (coordinateAxis 2)) :
    (∫ x, g x ∂W.mass i (Fin.cons (W.rankOneQuadratic (coordinateAxis 2)) b))=0 := by
  let μ (n : ℕ) := W.mass i (Fin.cons (W.rankOneQuadratic (coordinateAxis 2)) (B n))
  let K := tsupport V
  let d (j : Fin 3) (x : Space 3) := fderiv ℝ V x (coordinateAxis j)
  have cd (j) : Continuous (d j) := (smooth.continuous_fderiv (by decide)).clm_apply continuous_const
  have cs (j) : HasCompactSupport (d j) := compact.fderiv_apply ℝ _
  have bds (j : Fin 3) := W.mass_compact_bounds_of_locallyUniform i
    (fun n => Fin.cons (W.rankOneQuadratic (coordinateAxis j)) (B n)) (Fin.cons (W.rankOneQuadratic (coordinateAxis j)) b)
    (W.cons_fixed_limit B b lim _) compact (sv.trans di)
  obtain ⟨A,hA,bd⟩ := (bds 2).1
  obtain ⟨M,test⟩ := compact.exists_bound_of_continuousOn (cd 0).continuousOn
  let edge (n : ℕ) := ∫ᵛ x in E n∩K, d 0 x ∂•(W.coefficient i (B n) 0 2)
  have elim : Tendsto edge atTop (𝓝 0) := W.tendsto_cut_coefficient_of_diagonal i B 0 2 K
    (fun n => E n∩K) (fun _ => inter_subset_right) ((bds 0).2 zero) hA (abs_nonneg M) bd
    (fun _ => d 0) (fun _ x hx => (test x hx.2).trans (le_abs_self M))
  have csg : HasCompactSupport g := W.compact.of_isClosed_subset (isClosed_tsupport _) ((sg.trans di).trans interior_subset)
  have est (n) : (∫ x, g x ∂μ n) ≤ -(edge n) := by
    have row := div n V smooth compact sv 2
    change (∑ j, ∫ᵛ x in E n, d j x ∂•(W.coefficient i (B n) j 2))=0 at row
    rw [Fin.sum_univ_three] at row
    have mid : (∫ᵛ x in E n, d 1 x ∂•(W.coefficient i (B n) 1 2))=0 :=
      VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero (middle n)
    have axial : (∫ᵛ x in E n, d 0 x ∂•(W.coefficient i (B n) 0 2))=edge n := by
      apply VectorMeasure.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ((ms n).inter (isClosed_tsupport _).measurableSet)
        (ms n) inter_subset_left
      intro x hx
      have outside : x∉tsupport V := fun h => hx.2 ⟨hx.1,h⟩
      simp [d,fderiv_of_notMem_tsupport ℝ outside]
    have diag : (∫ᵛ x in E n, d 2 x ∂•(W.coefficient i (B n) 2 2))=∫ x in E n, d 2 x ∂μ n := by
      rw [coefficient,W.mixedHessianTensor_diagonal,VectorMeasure.restrict_toSignedMeasure (ms n),scalar_signed_integral]
    rw [axial,mid,diag,add_zero] at row
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=E n) (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (covers n h)))]
    exact (setIntegral_mono_on (cg.integrable_of_hasCompactSupport csg).integrableOn
      ((cd 2).integrable_of_hasCompactSupport (cs 2)).integrableOn (ms n) (lower n)).trans_eq (by linarith only [row])
  have conv := W.tendsto_mass_integral_of_locallyUniform i (fun n => Fin.cons (W.rankOneQuadratic (coordinateAxis 2)) (B n))
    (Fin.cons (W.rankOneQuadratic (coordinateAxis 2)) b) (W.cons_fixed_limit B b lim (W.rankOneQuadratic (coordinateAxis 2))) g cg (sg.trans di)
  have small : Tendsto (fun n => ∫ x, g x ∂μ n) atTop (𝓝 0) := squeeze_zero
    (fun _ => integral_nonneg nn) est (by simpa using elim.neg)
  exact tendsto_nhds_unique conv small

end AFEquality.Extrusion.MixedChartWindow
