/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NullExtremeInteriorBending
import AFEquality.PolarPairAnnihilationAlgebra
import AFEquality.DirectionalHessian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Chordwise passage to a singular second derivative against the affine
matrix pencil. Integrating by parts twice only differentiates the test. -/

noncomputable section
namespace AFEquality.Extrusion.PolarPair
open Set Filter MeasureTheory NullExtremeInterior
open scoped ContDiff Topology

variable {Y : Type*}

def transverseTest (ζ : Space 3 → ℝ) (w : Space 3 → Vec 2) (a b : Fin 2)
    (p q : Fin 3) (x : Space 3) :=
  ζ x * projection (w x) a p * projection (w x) b q

def chordVector (w : Vec 2) : Space 3 := WithLp.toLp 2 (direction w)
def chordPoint (b : Y → Space 3) (w : Y → Vec 2) (z : Y × ℝ) :=
  b z.1 + z.2 • chordVector (w z.1)
def pencil (A B : Y → Mat 2) (z : Y × ℝ) : Mat 2 := A z.1 + z.2 • B z.1

def chordTest (b : Y → Space 3) (w : Y → Vec 2) (A B : Y → Mat 2) (ζ : Space 3 → ℝ)
    (a c : Fin 2) (y : Y) (s : ℝ) := ζ (chordPoint b w (y,s)) * pencil A B (y,s) a c / 6

theorem chordTest_smooth (b : Y → Space 3) (w : Y → Vec 2) (A B : Y → Mat 2) {ζ : Space 3 → ℝ}
    (smooth : ContDiff ℝ ∞ ζ) (a c : Fin 2) (y : Y) :
    ContDiff ℝ ∞ (chordTest b w A B ζ a c y) := by
  change ContDiff ℝ ∞ (fun s : ℝ => ζ (b y + s • chordVector (w y)) * (A y a c + s * B y a c) / 6)
  fun_prop


theorem line_second (f : Space 3 → ℝ) (hf : ContDiff ℝ 2 f) (b d : Space 3) (s : ℝ) :
    deriv (deriv (fun t : ℝ => f (b+t • d))) s = actualHessian f (b+s • d) d d := by
  let l (t : ℝ) := b+t • d
  have dl (t) : HasDerivAt l d t := by simpa [l] using ((hasDerivAt_id' t).smul_const d).const_add b
  have df := hf.differentiable (by decide)
  have eq : deriv (fun t => f (l t)) = fun t => fderiv ℝ f (l t) d :=
    funext fun t => ((df (l t)).hasFDerivAt.comp_hasDerivAt t (dl t)).deriv
  change deriv (deriv (fun t => f (l t))) s = _
  rw [eq]
  have ddf := (hf.fderiv_right (m:=1) (by decide)).differentiable (by decide)
  simpa [actualHessian,l] using
    (((ddf (l s)).hasFDerivAt.comp_hasDerivAt s (dl s)).clm_apply (hasDerivAt_const s d)).deriv

private theorem parts {f h : ℝ → ℝ} (cf : ContDiff ℝ ∞ f) (ch : ContDiff ℝ ∞ h)
    (compact : HasCompactSupport h) :
    (∫ s, h s * deriv f s) = -(∫ s, deriv h s * f s) := by
  have df := (contDiff_infty_iff_deriv.mp cf).2
  have dh := (contDiff_infty_iff_deriv.mp ch).2
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => ((ch.differentiable (by simp)) x).hasDerivAt)
    (fun x _ => ((cf.differentiable (by simp)) x).hasDerivAt)
    ((ch.continuous.mul df.continuous).integrable_of_hasCompactSupport compact.mul_right)
    ((dh.continuous.mul cf.continuous).integrable_of_hasCompactSupport compact.deriv.mul_right)
    ((ch.continuous.mul cf.continuous).integrable_of_hasCompactSupport compact.mul_right)

theorem twice_parts {f h : ℝ → ℝ} (cf : ContDiff ℝ ∞ f) (ch : ContDiff ℝ ∞ h)
    (compact : HasCompactSupport h) :
    (∫ s, h s * deriv (deriv f) s) = ∫ s, f s * deriv (deriv h) s := by
  rw [parts (contDiff_infty_iff_deriv.mp cf).2 ch compact,
    parts cf (contDiff_infty_iff_deriv.mp ch).2 compact.deriv,neg_neg]
  simp only [mul_comm]

/-- The compact section of an ambient smooth test multiplied by a pencil
entry can be used directly in the defining identity of the bending measure. -/
theorem chordwise_limit {I : Set ℝ} (k : Measure ℝ) {g : ℝ → ℝ} (bend : IsBendOn g I k)
    (G : ℕ → ℝ → ℝ) (smooth : ∀ n, ContDiff ℝ ∞ (G n))
    (h : ℝ → ℝ) (ch : ContDiff ℝ ∞ h) (compact : HasCompactSupport h) (inside : tsupport h ⊆ I)
    {M : ℝ} (bound : ∀ n s, s ∈ tsupport h → ‖G n s‖ ≤ M)
    (lim : ∀ s ∈ tsupport h, Tendsto (fun n => G n s) atTop (𝓝 (g s))) :
    Tendsto (fun n => ∫ s in I, h s * deriv (deriv (G n)) s) atTop
      (𝓝 (∫ s, h s ∂k)) := by
  let dd := deriv (deriv h)
  have hdd := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp ch).2).2
  have outside (s : ℝ) (hs : s ∉ tsupport h) : dd s = 0 :=
    deriv_of_notMem_tsupport fun hmem => hs (tsupport_deriv_subset hmem)
  have parts_on (n : ℕ) : (∫ s in I, h s * deriv (deriv (G n)) s) = ∫ s, G n s * dd s := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs => by
      rw [image_eq_zero_of_notMem_tsupport (fun hx => hs (inside hx)),zero_mul])]
    exact twice_parts (smooth n) ch compact
  simp_rw [parts_on]
  rw [bend h ch compact inside]
  refine tendsto_integral_of_dominated_convergence (fun s => M * ‖dd s‖)
    (fun n => ((smooth n).continuous.mul hdd.continuous).aestronglyMeasurable)
    ((hdd.continuous.norm.integrable_of_hasCompactSupport compact.deriv.deriv.norm).const_mul _) ?_ ?_
  · intro n
    filter_upwards with s
    by_cases mem : s ∈ tsupport h
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (bound n s mem) (norm_nonneg _)
    · simp [outside s mem]
  · filter_upwards with s
    by_cases mem : s ∈ tsupport h
    · exact (lim s mem).mul_const _
    · simp [dd,show deriv (deriv h) s = 0 from outside s mem]

/-- Integrating the chord formula over labels permits merely measurable
pencil entries. The dominating function is the integral of the second
derivative of the compact test along the chord. -/
theorem integrated_chordwise_limit {Y : Type*} [MeasurableSpace Y] (β : Measure Y)
    (I : Set ℝ) (k : Y → Measure ℝ) (g : Y → ℝ → ℝ) (G : ℕ → Y → ℝ → ℝ)
    (h : Y → ℝ → ℝ) (bend : ∀ y, IsBendOn (g y) I (k y))
    (smooth : ∀ n y, ContDiff ℝ ∞ (G n y)) (ch : ∀ y, ContDiff ℝ ∞ (h y))
    (compact : ∀ y, HasCompactSupport (h y)) (inside : ∀ y, tsupport (h y) ⊆ I)
    (M : ℝ) (bound : ∀ n y s, s ∈ tsupport (h y) → ‖G n y s‖ ≤ M)
    (lim : ∀ y s, s ∈ tsupport (h y) → Tendsto (fun n => G n y s) atTop (𝓝 (g y s)))
    (meas : ∀ n, AEStronglyMeasurable (fun y => ∫ s in I,
      h y s * deriv (deriv (G n y)) s) β)
    (int : Integrable (fun y => M * ∫ s, ‖deriv (deriv (h y)) s‖) β) :
    Tendsto (fun n => ∫ y, ∫ s in I, h y s * deriv (deriv (G n y)) s ∂volume ∂β) atTop
      (𝓝 (∫ y, ∫ s, h y s ∂(k y) ∂β)) := by
  apply tendsto_integral_of_dominated_convergence _ meas int _ (Eventually.of_forall (fun y =>
    chordwise_limit (k y) (bend y) (fun n => G n y) (fun n => smooth n y)
      (h y) (ch y) (compact y) (inside y) (fun n => bound n y) (lim y)))
  intro n
  filter_upwards with y
  let dd := deriv (deriv (h y))
  have hdd := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (ch y)).2).2
  have loc : (∫ s in I, h y s * deriv (deriv (G n y)) s) = ∫ s, G n y s * dd s := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs => by
      rw [image_eq_zero_of_notMem_tsupport (fun hx => hs (inside y hx)),zero_mul])]
    exact twice_parts (smooth n y) (ch y) (compact y)
  rw [loc,← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono
  · exact (((smooth n y).continuous.mul hdd.continuous).integrable_of_hasCompactSupport
      (compact y).deriv.deriv.mul_left).norm
  · exact (hdd.continuous.norm.integrable_of_hasCompactSupport (compact y).deriv.deriv.norm).const_mul M
  · intro s
    change ‖G n y s * dd s‖ ≤ M * ‖dd s‖
    by_cases hs : s ∈ tsupport (h y)
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (bound n y s hs) (norm_nonneg _)
    · have z : dd s = 0 := deriv_of_notMem_tsupport fun hmem => hs (tsupport_deriv_subset hmem)
      simp [dd] at z
      simp [dd,z]

end AFEquality.Extrusion.PolarPair
