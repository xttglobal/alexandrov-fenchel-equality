/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! Choice of transverse blow-up centers at prescribed scales. Integrating
centered second differences avoids choosing a point of density for a
possibly singular second-derivative measure. -/

noncomputable section
namespace AFEquality.Parabolic
open Set MeasureTheory

def lineBend (F : ℝ → ℝ) (r t : ℝ) := F (t+r)-F t-(F t-F (t-r))

private theorem bend_integral (F : ℝ → ℝ) (cf : Continuous F) (a b r : ℝ) :
    (∫ t in a..b, lineBend F r t) =
      (∫ t in b-r..b, F (t+r)-F t) - ∫ t in a-r..a, F (t+r)-F t := by
  let d (t : ℝ) := F (t+r)-F t
  have cd : Continuous d := (cf.comp (continuous_id.add continuous_const)).sub cf
  have eq : lineBend F r = fun t => d t-d (t-r) := by funext t; simp [lineBend,d]
  have cs : Continuous (fun t : ℝ => d (t-r)) := cd.comp (continuous_id.sub continuous_const)
  rw [eq,intervalIntegral.integral_sub (f := d) (g := fun t => d (t-r))
    (cd.intervalIntegrable _ _) (cs.intervalIntegrable _ _),intervalIntegral.integral_comp_sub_right d]
  exact intervalIntegral.integral_interval_sub_interval_comm'
    (cd.intervalIntegrable (μ := volume) a b) (cd.intervalIntegrable (a-r) (b-r)) (cd.intervalIntegrable a (a-r))

private theorem endpoint_integrals {F : ℝ → ℝ} (cf : Continuous F) {a b r l h : ℝ} (hr : 0 ≤ r)
    (left : ∀ t ∈ Icc (a-r) a, F (t+r)-F t ≤ l*r)
    (right : ∀ t ∈ Icc (b-r) b, h*r ≤ F (t+r)-F t) :
    (h-l)*r^2 ≤ ∫ t in a..b, lineBend F r t := by
  let d (t : ℝ) := F (t+r)-F t
  have cd : Continuous d := (cf.comp (continuous_id.add continuous_const)).sub cf
  have lower := intervalIntegral.integral_mono_on (μ := volume) (show b-r ≤ b by linarith)
    (f := fun _ => h*r) (g := d) (continuous_const.intervalIntegrable _ _) (cd.intervalIntegrable _ _) right
  have upper := intervalIntegral.integral_mono_on (μ := volume) (show a-r ≤ a by linarith)
    (f := d) (g := fun _ => l*r) (cd.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) left
  rw [intervalIntegral.integral_const] at lower upper
  rw [bend_integral F cf]
  change (h-l)*r^2 ≤ (∫ t in b-r..b, d t) - ∫ t in a-r..a, d t
  simp only [smul_eq_mul] at lower upper
  nlinarith only [lower,upper]

private theorem separated_secants {F : ℝ → ℝ} {I : Set ℝ} (cv : ConvexOn ℝ I F) {a b c d : ℝ}
    (ai : a ∈ I) (bi : b ∈ I) (ci : c ∈ I) (di : d ∈ I) (ab : a<b) (bc : b<c) (cd : c<d) :
    (F b-F a)/(b-a) ≤ (F d-F c)/(d-c) :=
  (cv.slope_mono_adjacent ai ci ab bc).trans (cv.slope_mono_adjacent bi di bc cd)

private theorem integrated_small_bend {F : ℝ → ℝ} (cf : Continuous F) {a r : ℝ} (ha : 0<a)
    (hr : 0<r) (small : r<a) (cv : ConvexOn ℝ (Icc (-4*a) (4*a)) F) :
    ((F a-F 0)/a - (F 0-F (-a))/a)*r^2 ≤ ∫ t in (-2*a)..(2*a), lineBend F r t := by
  apply endpoint_integrals cf hr.le
  · intro t ht
    have order := separated_secants cv (a := t) (b := t+r) (c := -a) (d := 0)
      (by constructor <;> linarith [ht.1,ht.2]) (by constructor <;> linarith [ht.1,ht.2])
      (by constructor <;> linarith) (by constructor <;> linarith) (by linarith) (by linarith [ht.2]) (by linarith)
    simpa only [add_sub_cancel_left,zero_sub,neg_neg,div_le_iff₀ hr] using order
  · intro t ht
    have order := separated_secants cv (a := 0) (b := a) (c := t) (d := t+r)
      (by constructor <;> linarith) (by constructor <;> linarith)
      (by constructor <;> linarith [ht.1,ht.2]) (by constructor <;> linarith [ht.1,ht.2])
      ha (by linarith [ht.1]) (by linarith)
    simpa only [sub_zero,add_sub_cancel_left,le_div_iff₀ hr] using order

/-- A single constant works for every sufficiently small input scale, even
when the convex trace has singular bend. The center always stays in a
fixed compact interval strictly inside the chart. -/
theorem exists_controlled_lineBend {F : ℝ → ℝ} (cf : Continuous F) {a : ℝ} (ha : 0<a)
    (cv : ConvexOn ℝ (Icc (-4*a) (4*a)) F) {L : NNReal} (lip : LipschitzOnWith L F (Icc (-4*a) (4*a)))
    (bend : 2*F 0 < F (-a)+F a) {R : ℝ} (rad : 1 ≤ R) :
    ∃ C : ℝ, 0<C ∧ ∀ r : ℝ, 0<r → R*r<a → ∃ t ∈ Icc (-2*a) (2*a),
      0 < lineBend F r t ∧ lineBend F (R*r) t ≤ C*lineBend F r t := by
  let v := (F a-F 0)/a-(F 0-F (-a))/a
  have hv : 0<v := by dsimp only [v]; rw [← sub_div,div_pos_iff_of_pos_right ha]; linarith
  let C := (2*(L:ℝ)*R^2+1)/v
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro r hr small
  have hrR : r ≤ R*r := by simpa using mul_le_mul_of_nonneg_right rad hr.le
  let d := R*r
  have hd : 0<d := hr.trans_le hrR
  let I := Icc (-4*a) (4*a)
  have dlo {t} (ht : t ∈ I) (hu : t+d ∈ I) : |F (t+d)-F t| ≤ L*d := by
    simpa only [Real.dist_eq,add_sub_cancel_left,abs_of_pos hd] using lip.dist_le_mul _ hu _ ht
  have lower := integrated_small_bend cf ha hr (hrR.trans_lt small) cv
  have upper : (∫ t in (-2*a)..(2*a), lineBend F d t) ≤ 2*L*d^2 := by
    have cb : Continuous (fun x => F (x+d)-F x) := (cf.comp (continuous_id.add continuous_const)).sub cf
    have left : ∀ t ∈ Icc (-2*a-d) (-2*a), -(L*d) ≤ F (t+d)-F t := by
      intro t ht
      exact (abs_le.mp (dlo (by constructor <;> linarith [ht.1,ht.2]) (by constructor <;> linarith [ht.1,ht.2]))).1
    have right : ∀ t ∈ Icc (2*a-d) (2*a), F (t+d)-F t ≤ L*d := by
      intro t ht
      exact (abs_le.mp (dlo (by constructor <;> linarith [ht.1,ht.2]) (by constructor <;> linarith [ht.1,ht.2]))).2
    have lo := intervalIntegral.integral_mono_on (μ := volume) (show -2*a-d ≤ -2*a by linarith)
      (continuous_const.intervalIntegrable _ _) (cb.intervalIntegrable _ _) left
    have hi := intervalIntegral.integral_mono_on (μ := volume) (show 2*a-d ≤ 2*a by linarith)
      (cb.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) right
    rw [intervalIntegral.integral_const] at lo hi
    rw [bend_integral F cf]
    simp only [smul_eq_mul] at lo hi
    nlinarith only [lo,hi]
  have fcont (s : ℝ) : Continuous (lineBend F s) := by unfold lineBend; fun_prop
  have win : ∃ t ∈ Icc (-2*a) (2*a), lineBend F d t < C*lineBend F r t := by
    by_contra! all
    have int := intervalIntegral.integral_mono_on (μ := volume) (show -2*a ≤ 2*a by linarith)
      ((continuous_const.mul (fcont r)).intervalIntegrable _ _) ((fcont d).intervalIntegrable _ _) all
    change (∫ t in (-2*a)..(2*a), C*lineBend F r t) ≤ ∫ t in (-2*a)..(2*a), lineBend F d t at int
    rw [intervalIntegral.integral_const_mul] at int
    have scaled := mul_le_mul_of_nonneg_left lower hC.le
    change C*(v*r^2) ≤ _ at scaled
    rw [← mul_assoc,show C*v=2*L*R^2+1 from div_mul_cancel₀ _ hv.ne'] at scaled
    change (∫ t in (-2*a)..(2*a), lineBend F d t) ≤ 2*L*(R*r)^2 at upper
    nlinarith only [scaled.trans (int.trans upper),sq_pos_of_pos hr]
  obtain ⟨t,ht,gap⟩ := win
  have nonneg : 0 ≤ lineBend F d t := by
    have s := cv.slope_mono_adjacent (x := t-d) (y := t) (z := t+d)
      (by constructor <;> linarith [ht.1,ht.2]) (by constructor <;> linarith [ht.1,ht.2]) (by linarith) (by linarith)
    simp only [add_sub_cancel_left,sub_sub_cancel,div_le_div_iff_of_pos_right hd] at s
    dsimp [lineBend]
    linarith
  exact ⟨t,ht,pos_of_mul_pos_right (nonneg.trans_lt gap) hC.le,gap.le⟩

end AFEquality.Parabolic
