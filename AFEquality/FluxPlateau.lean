/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.MetricSpace.Bounded

/-! A smooth plateau cutoff for the positive gap in the mixed-Hessian vessel. -/

noncomputable section
namespace AFEquality
open Set Filter
open scoped Topology ContDiff

def fluxPlateau (t : ℝ) := 1-Real.smoothTransition (2*t-1)

theorem fluxPlateau_smooth : ContDiff ℝ ∞ fluxPlateau := by
  unfold fluxPlateau
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem fluxPlateau_range (t : ℝ) : 0 ≤ fluxPlateau t ∧ fluxPlateau t ≤ 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem fluxPlateau_one {t : ℝ} (h : t ≤ 1/2) : fluxPlateau t = 1 := by
  simp [fluxPlateau,Real.smoothTransition.zero_of_nonpos (show 2*t-1 ≤ 0 by linarith)]

theorem fluxPlateau_zero {t : ℝ} (h : 1 ≤ t) : fluxPlateau t = 0 := by
  simp [fluxPlateau,Real.smoothTransition.one_of_one_le (show 1 ≤ 2*t-1 by linarith)]

theorem deriv_fluxPlateau_zero {t : ℝ} (h : t ∉ Icc (1/2) 1) : deriv fluxPlateau t=0 := by
  rcases lt_or_ge t (1/2) with small|large
  · have e : fluxPlateau =ᶠ[𝓝 t] (fun _ => (1:ℝ)) := (gt_mem_nhds small).mono (fun _ hy => fluxPlateau_one hy.le)
    rw [e.deriv_eq,deriv_const]
  · have gt : 1<t := lt_of_not_ge (fun g => h ⟨large,g⟩)
    have e : fluxPlateau =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := (lt_mem_nhds gt).mono (fun _ hy => fluxPlateau_zero hy.le)
    rw [e.deriv_eq,deriv_const]

theorem deriv_fluxPlateau_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv fluxPlateau x| ≤ C := by
  have cont : Continuous (deriv fluxPlateau) := fluxPlateau_smooth.continuous_deriv (by simp)
  obtain ⟨r,b⟩ := (isCompact_Icc (a:=(1/2:ℝ)) (b:=1)).exists_bound_of_continuousOn cont.continuousOn
  refine ⟨max 0 r,le_max_left _ _,fun x => ?_⟩
  by_cases mem : x ∈ Icc (1/2:ℝ) 1
  · exact (b x mem).trans (le_max_right _ _)
  · rw [deriv_fluxPlateau_zero mem,abs_zero]; exact le_max_left _ _

end AFEquality
