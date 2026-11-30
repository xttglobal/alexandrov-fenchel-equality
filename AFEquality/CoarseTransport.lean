/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PathTransport

/-! Absorption of the transported endpoint error. -/

noncomputable section
open Finset
namespace AFEquality

/-- For a fixed trace in the nullspace of the coarse tuple, the
martingale estimate and the radius estimate transfer its endpoint error
back to the original test. The finite masses may vanish. -/
theorem coarse_transport_estimate {ι : Type*} [Fintype ι] (m τ g y r : ι → ℝ)
    (L B c ε Y : ℝ) (hm : ∀ i, 0 ≤ m i) (positive : ∀ i, 0 < τ i)
    (hg : ∀ i, (g i)^2 ≤ L^2) (hr : ∀ i, (r i)^2 ≤ B^2)
    (hc : 0 < c) (small : ε ≤ c/8)
    (radius : ∑ i, m i*((τ i-1)^2/τ i) ≤ ε)
    (motion : ∑ i, m i*((y i-g i)^2/τ i) ≤ L^2*ε)
    (trace : c*B^2 ≤ ∑ i, m i*(r i)^2)
    (endpoint : ∑ i, m i*(y i-r i)^2 ≤ Y) :
    ∑ i, m i*(g i-r i)^2 ≤ 4*Y+(20+8*(∑ i, m i)/c)*L^2*ε := by
  let X := ∑ i, m i*(g i-r i)^2
  let a := ∑ i, m i
  have xnonneg : 0 ≤ X := sum_nonneg fun i _ => mul_nonneg (hm i) (sq_nonneg _)
  have radial (i : ι) : 0 ≤ (τ i-1)^2/τ i := div_nonneg (sq_nonneg _) (positive i).le
  have eps : 0 ≤ ε := (sum_nonneg fun i _ => mul_nonneg (hm i) (radial i)).trans radius
  have test (i : ι) : (g i-r i)^2 ≤
      8*((y i-g i)^2/τ i) + 2*(y i-r i)^2 + (2*(L^2+B^2))*((τ i-1)^2/τ i) := by
    have rem := mul_nonneg (show 0 ≤ 2*(L^2+B^2) by positivity) (radial i)
    by_cases bound : τ i ≤ 4
    · have divp := div_nonneg (sq_nonneg (y i-g i)) (positive i).le
      have cmp := mul_le_mul_of_nonneg_right bound divp
      rw [mul_div_cancel₀ _ (positive i).ne'] at cmp
      nlinarith only [sq_nonneg ((g i-y i)-(y i-r i)),cmp,rem]
    · have t := lt_of_not_ge bound
      have rr : 1 ≤ (τ i-1)^2/τ i := (le_div_iff₀ (positive i)).mpr
        (by nlinarith only [t,sq_nonneg (τ i-4)])
      have large := mul_le_mul_of_nonneg_left rr (show 0 ≤ 2*(L^2+B^2) by positivity)
      nlinarith only [hg i,hr i,sq_nonneg (g i+r i),large,sq_nonneg (y i-r i),
        div_nonneg (sq_nonneg (y i-g i)) (positive i).le]
  have total : X ≤ 8*(∑ i, m i*((y i-g i)^2/τ i)) + 2*(∑ i, m i*(y i-r i)^2) +
      (2*(L^2+B^2))*(∑ i, m i*((τ i-1)^2/τ i)) := by
    simp only [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    exact (mul_le_mul_of_nonneg_left (test i) (hm i)).trans_eq (by ring)
  have coerce : c*B^2 ≤ 2*X+2*L^2*a := by
    apply trace.trans
    dsimp only [X,a]
    simp only [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have bound : (r i)^2 ≤ 2*(g i-r i)^2+2*L^2 := by
      nlinarith only [sq_nonneg (2*g i-r i),hg i]
    exact (mul_le_mul_of_nonneg_left bound (hm i)).trans_eq (by ring)
  have all : X ≤ 10*L^2*ε + 2*Y + 2*B^2*ε := by
    nlinarith only [total,motion,endpoint,mul_le_mul_of_nonneg_left radius
      (show 0 ≤ 2*(L^2+B^2) by positivity)]
  have absorb := mul_le_mul_of_nonneg_right (show 4*ε ≤ c/2 by linarith) xnonneg
  change X ≤ 4*Y+(20+8*a/c)*L^2*ε
  calc X ≤ (4*Y*c+(20*c+8*a)*L^2*ε)/c := (le_div_iff₀ hc).mpr (by
         nlinarith only [mul_le_mul_of_nonneg_left all hc.le,
           mul_le_mul_of_nonneg_right coerce (show 0 ≤ 2*ε by linarith),absorb])
       _ = _ := by field_simp

end AFEquality
