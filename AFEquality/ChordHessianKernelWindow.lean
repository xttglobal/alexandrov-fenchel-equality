/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChordHessianKernelTests

/-! The weak Hessian kills a continuous field of locally uniform affine
chords. No derivative of the chord field is used. -/

noncomputable section
namespace AFEquality.ChordHessianKernel
open Set Filter MeasureTheory Metric WallEdge Matrix
open scoped Topology

theorem kernel_window (H : Tensor 3) {U : Set (Space 3)} (op : IsOpen U)
    (D : Space 3 → Space 3) (cd : ContinuousOn D U) {f : Space 3 → ℝ}
    (cv : ConvexOn ℝ univ f) (hf : IsHessianOn H f U) {l : ℝ} (lp : 0<l)
    (flat : ∀ x ∈ U, ∀ t ∈ Ioo (-l) l, second f x (t • D x) = 0) :
    ∀ᵐ x ∂(control H).restrict U, density H x *ᵥ (fun i => D x i) = 0 := by
  have cf := continuousOn_univ.mp (cv.continuousOn isOpen_univ)
  apply kernel_of_frozen_bounds _ _ _ _ (density_symm H op hf)
  · intro v
    apply nonneg_of_tests _ op _ (quad_bounded H v)
    intro ζ h nn
    rw [weak_density H cf hf h]
    apply ge_of_tendsto' (translated_second cf h v)
    intro t
    exact div_nonneg (integral_nonneg fun x => mul_nonneg (second_nonneg cv _ _) (nn _)) (sq_nonneg _)
  · intro v n
    let e := radius n
    have ep : 0<e := radius_pos n
    let V := U ∩ (fun x => dist v (D x)) ⁻¹' Iio e
    have vo : IsOpen V := ((continuous_dist.comp_continuousOn (continuousOn_const.prodMk cd)) : ContinuousOn (fun x => dist v (D x)) U).isOpen_inter_preimage op isOpen_Iio
    have sub : V ⊆ U := inter_subset_left
    have bound : ∀ᵐ x ∂(control H).restrict V, quad (density H x) v ≤ 18*e^2 := by
      apply weighted_order H vo (quad_bounded H v) (bounded_const _)
      intro ζ h nn
      have hU : TestOn U ζ := ⟨h.1,h.2.1,h.2.2.trans sub⟩
      have small : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ tsupport ζ, second f x ((2*t) • D x)=0 := by
        filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (half_pos lp)).filter_mono nhdsWithin_le_nhds] with t ht lt x hx
        exact flat x (hU.2.2 hx) _ ⟨by linarith [show 0<t from ht],by linarith⟩
      have osc (x) (hx : x ∈ tsupport ζ) (i) : |v i-D x i| ≤ e := by
        have hnorm := PiLp.norm_apply_le (p:=2) (v-D x) i
        exact hnorm.trans (le_of_lt (show ‖v-D x‖ < e by simpa [dist_eq_norm] using (h.2.2 hx).2))
      have le := weak_frozen_le cv h nn D v ep osc small
      rw [← weak_density H cf hf hU] at le
      simp_rw [← weak_density H cf hf hU,quad_axis] at le
      refine le.trans ?_
      have b := bounded_test h.1.continuous h.2.1
      have comp (i : Fin 3) :
          (∫ x, ζ x*((6*e)^2*density H x i i) ∂control H) ≤ ∫ x, ζ x*(6*e)^2 ∂control H := by
        apply integral_mono ((b.mul ((bounded_const _).mul (density_bounded H i i))).integrable _)
          ((b.mul (bounded_const _)).integrable _)
        intro x
        exact mul_le_mul_of_nonneg_left (by
          have bd : density H x i i ≤ 1 := max_le (by norm_num) (min_le_right _ _)
          nlinarith only [mul_le_mul_of_nonneg_left bd (sq_nonneg (6*e))]) (nn x)
      have le' := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => comp i)) (by norm_num : (0:ℝ)≤1/6)
      refine le'.trans_eq ?_
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,integral_mul_const]
      ring
    have ha := (ae_restrict_iff' vo.measurableSet).mp bound
    filter_upwards [ae_restrict_of_ae ha,ae_restrict_mem (μ:=control H) op.measurableSet] with x h hx
    exact fun d => h ⟨hx,d⟩

end AFEquality.ChordHessianKernel
