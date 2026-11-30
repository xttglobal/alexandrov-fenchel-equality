/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChordHessianKernelLimit
import AFEquality.ChordHessianKernelSecants
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Group.Integral

noncomputable section
namespace AFEquality.ChordHessianKernel
open Set MeasureTheory Filter WallEdge Metric
open scoped Topology ContDiff

private theorem pair_shift {n : ℕ} (u f : Space n → ℝ) (v : Space n) (t : ℝ) :
    pairing u f v t = ∫ x, u (x-t • v)*f x := by
  simpa [pairing] using integral_add_right_eq_self
    (μ := (volume : Measure (Space n))) (fun x => u (x-t • v)*f x) (t • v)

private theorem prod_int {n : ℕ} {f g : Space n → ℝ} (c : Continuous f) (h : Continuous g)
    (s : HasCompactSupport g) : Integrable (fun x => f x*g x) :=
  (c.mul h).integrable_of_hasCompactSupport s.mul_left

theorem translated_second {n : ℕ} {O : Set (Space n)} {f ζ : Space n → ℝ} (cf : Continuous f)
    (h : TestOn O ζ) (v : Space n) :
    Tendsto (fun t => (∫ x, second f x (t • v)*ζ x)/t^2)
      (𝓝[>] 0) (𝓝 (∫ x, f x*dir v (dir v ζ) x)) := by
  obtain ⟨r,hr⟩ := (isBounded_iff_subset_ball (0:Space n)).mp h.2.1.isBounded
  let R := |r|+‖v‖+1
  let b : ContDiffBump (0 : Space n) := ⟨R,R+1,by dsimp [R]; positivity,by linarith⟩
  let u := fun x => b x*f x
  have cu : Continuous u := b.continuous.mul cf
  have iu : Integrable u := cu.integrable_of_hasCompactSupport b.hasCompactSupport.mul_right
  have agree (x : Space n) (hx : x ∈ tsupport ζ) (s : ℝ) (hs : |s| ≤ 1) :
      u (x+s • v) = f (x+s • v) := by
    have hnorm := mem_ball_zero_iff.mp (hr hx)
    have le : ‖x+s • v‖ ≤ R := by
      calc _ ≤ ‖x‖+‖s • v‖ := norm_add_le .. 
           _ ≤ R := by
             rw [norm_smul,Real.norm_eq_abs]; dsimp [R]
             linarith [le_abs_self r,mul_le_mul_of_nonneg_right hs (norm_nonneg v)]
    simp [u,b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr le)]
  have agree₀ (x) (hx : x ∈ tsupport ζ) : u x = f x := by simpa using agree x hx 0 (by norm_num)
  have he : (∫ x, u x*dir v (dir v ζ) x) = ∫ x, f x*dir v (dir v ζ) x := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport ζ
    · rw [agree₀ _ hx]
    · have hout : x ∉ tsupport (dir v (dir v ζ)) := fun h => hx
          ((tsupport_fderiv_apply_subset ℝ v) ((tsupport_fderiv_apply_subset ℝ v) h))
      simp [image_eq_zero_of_notMem_tsupport hout]
  rw [← he]
  refine (pairing_second_limit iu h v).congr' ?_
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t ht hlt
  have ht' : |t| ≤ 1 := by rw [abs_of_pos (show t>0 from ht)]; exact hlt.le
  have hm : |(-t)| ≤ 1 := by simpa using ht'
  have a := prod_int (cu.comp (continuous_id.sub continuous_const)) h.1.continuous h.2.1
    (g := ζ) (f := fun x => u (x-t • v))
  have b' := prod_int (cu.comp (continuous_id.add continuous_const)) h.1.continuous h.2.1
    (g := ζ) (f := fun x => u (x+t • v))
  have c := prod_int cu h.1.continuous h.2.1
  simp only [pair_shift,neg_smul,sub_neg_eq_add,zero_smul,sub_zero]
  congr 1
  rw [← integral_add a b',← integral_const_mul,← integral_sub (a.fun_add b') (c.const_mul 2)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport ζ
  · have mn := agree x hx (-t) hm
    rw [neg_smul,← sub_eq_add_neg] at mn
    rw [mn,agree x hx t ht',agree₀ x hx]
    unfold second
    ring
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- Compact smooth nonnegative tests identify the weak directional second
derivative, even if the underlying convex function has a kink. -/
theorem weak_frozen_le {O : Set (Space 3)} {f ζ : Space 3 → ℝ}
    (cv : ConvexOn ℝ univ f) (hζ : TestOn O ζ) (nn : ∀ x, 0 ≤ ζ x)
    (d : Space 3 → Space 3) (v : Space 3) {ε : ℝ} (hε : 0 < ε)
    (osc : ∀ x ∈ tsupport ζ, ∀ i, |v i-d x i| ≤ ε)
    (flat : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ tsupport ζ, second f x ((2*t) • d x) = 0) :
    (∫ x, f x*dir v (dir v ζ) x) ≤ (1/6:ℝ) * ∑ i : Fin 3,
      ∫ x, f x*dir ((6*ε) • axis i) (dir ((6*ε) • axis i) ζ) x := by
  have cf := continuousOn_univ.mp (cv.continuousOn isOpen_univ)
  have lim := translated_second cf hζ v
  have other (i : Fin 3) := translated_second cf hζ ((6*ε) • axis i)
  apply le_of_tendsto_of_tendsto lim ((tendsto_finsetSum _ fun i _ => other i).const_mul _) 
  filter_upwards [flat,self_mem_nhdsWithin] with t ht pt
  let Z (i : Fin 3) (x : Space 3) := second f x (t • ((6*ε) • axis i))*ζ x
  have int (d : Space 3) : Integrable (fun x => second f x d*ζ x) := by
    apply prod_int _ hζ.1.continuous hζ.2.1
    unfold second
    fun_prop
  have eq : ∑ i : Fin 3, (∫ x, Z i x)/t^2 = (∫ x, ∑ i : Fin 3, Z i x)/t^2 := by
    rw [← Finset.sum_div,integral_finsetSum _ (fun i _ => int _)]
  change _ ≤ (1/6:ℝ) * ∑ i : Fin 3, (∫ x, Z i x)/t^2
  rw [eq,← mul_div_assoc,← integral_const_mul]
  apply div_le_div_of_nonneg_right _ (sq_nonneg t)
  apply integral_mono (int _) ((integrable_finsetSum _ fun i _ => int _).const_mul _)
  intro x
  by_cases hx : x ∈ tsupport ζ
  · have hh := mul_le_mul_of_nonneg_right (frozen_second_le cv x v (d x) pt hε (osc x hx) (ht x hx)) (nn x)
    simpa only [Z,smul_smul,show t*(6*ε)=6*ε*t by ring,← Finset.sum_mul,mul_assoc] using hh
  · simp [Z,image_eq_zero_of_notMem_tsupport hx]

end AFEquality.ChordHessianKernel
