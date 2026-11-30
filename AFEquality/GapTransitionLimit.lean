/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FluxLayerLimit

/-! The plateau cutoffs of uniformly approximated gaps converge on the fixed compact testing set. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory Filter
open scoped Topology
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

theorem gap_plateau_limit {K : Set X} (mk : MeasurableSet K) (w : X → ℝ) (mw : Measurable w)
    (v : ℕ → X → ℝ) (mv : ∀ n, Measurable (v n)) (F : X → ℝ) (hF : IntegrableOn F K μ)
    (δ : ℕ → ℝ) (pos : ∀ n, 0<δ n) (t : Tendsto δ atTop (𝓝 0)) (nn : ∀ x∈K, 0≤w x)
    (close : ∀ n x, x∈K → |v n x-w x| ≤ δ n/4) :
    Tendsto (fun n => ∫ x in K, fluxPlateau (v n x/δ n)*F x ∂μ) atTop
      (𝓝 (∫ x in K ∩ {x | w x=0}, F x ∂μ)) := by
  let Z := {x | w x=0}
  have mz : MeasurableSet Z := measurableSet_eq_fun mw measurable_const
  have pt (x : X) (mem : x ∈ K) :
      Tendsto (fun n => fluxPlateau (v n x/δ n)*F x) atTop (𝓝 (Z.indicator F x)) := by
    apply tendsto_const_nhds.congr'
    by_cases z : w x=0
    · refine Filter.Eventually.of_forall fun n => ?_
      have near := (abs_le.mp (close n x mem)).2
      change Z.indicator F x=fluxPlateau (v n x/δ n)*F x
      rw [z,sub_zero] at near
      rw [indicator_of_mem (show x∈Z from z),fluxPlateau_one ((div_le_iff₀ (pos n)).mpr (by linarith [pos n])),one_mul]
    · have wp := lt_of_le_of_ne (nn x mem) (Ne.symm z)
      filter_upwards [(tendsto_order.mp t).2 (w x/2) (half_pos wp)] with n small
      change Z.indicator F x=fluxPlateau (v n x/δ n)*F x
      rw [indicator_of_notMem (show x∉Z from z),fluxPlateau_zero ((one_le_div (pos n)).mpr (by linarith [(abs_le.mp (close n x mem)).1])),zero_mul]
  have lim := tendsto_integral_of_dominated_convergence (μ:=μ.restrict K) (fun x => ‖F x‖)
    (fun n => (fluxPlateau_smooth.continuous.measurable.comp ((mv n).div_const _)).aestronglyMeasurable.mul hF.1)
    hF.norm (fun n => Filter.Eventually.of_forall fun x => by
      change ‖fluxPlateau (v n x/δ n)*F x‖≤‖F x‖
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (fluxPlateau_range _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (fluxPlateau_range _).2)
    ((ae_restrict_mem mk).mono pt)
  rw [integral_indicator mz,Measure.restrict_restrict mz,inter_comm] at lim
  exact lim

end AFEquality
