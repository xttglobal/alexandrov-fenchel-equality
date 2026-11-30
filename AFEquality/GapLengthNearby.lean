/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapExclusion
import AFEquality.ChartFlats

/-! The approximation of an extreme point by extreme points of nearby
flat lines, using the common affine germs of the chord dichotomy
or of the line alternative. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module
open scoped Topology

/-- At a three-entry extreme point in dimension three the sum has no
nonzero symmetric flat direction. This is the full-index rank test. -/
theorem no_common_flat_at_function_extreme {F : Fin 3 → Space 3 → ℝ} {x v : Space 3}
    (hx : x ∈ Extrusion.functionExtremePoints F)
    (flat : v ∈ symmetricFlatDirections (∑ i, F i) x) : v = 0 := by
  let S := Submodule.span ℝ (symmetricFlatDirections (∑ i, F i) x)
  have rank := hx Finset.univ Finset.univ_nonempty
  have zero : finrank ℝ S = 0 := by
    change finrank ℝ S + (Finset.univ : Finset (Fin 3)).card ≤ 3 at rank
    simp only [Finset.card_univ,Fintype.card_fin] at rank
    omega
  have mem : v ∈ S := Submodule.subset_span flat
  rwa [Submodule.finrank_eq_zero.mp zero,Submodule.mem_bot] at mem

/-- If a fixed short interval misses the extreme set on infinitely many
converging lines, all entries obey the midpoint identity along that
interval. Continuity gives a common flat through the limiting extreme
point. The affine-germ hypothesis is exactly the line alternative,
restricted to the coordinate window. -/
theorem nearby_flat_lines_meet_extreme {F : Fin 3 → Space 3 → ℝ} {E : Set (Space 3)}
    {x v : Space 3} (ext : x ∈ Extrusion.functionExtremePoints F) (nz : v ≠ 0)
    {N : Set (Space 3)} (cont : ∀ i, ContinuousOn (F i) N)
    (line : ℕ → ℝ → Space 3) {r : ℝ} (hr : 0 < r)
    (approach : ∀ s ∈ Ioo (-r) r, Tendsto (fun n => line n s) atTop (𝓝 (x+s • v)))
    (inside : ∀ s ∈ Ioo (-r) r, x+s • v ∈ N ∧ ∀ᶠ n in atTop, line n s ∈ N)
    (germs : ∀ᶠ n in atTop, ∀ s ∈ Ioo (-r) r, line n s ∉ E → ∀ i,
      ∃ a b : ℝ, (fun t => F i (line n t)) =ᶠ[𝓝 s] (fun t => a*t+b)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∃ s : ℝ, |s| < ε ∧ line n s ∈ E := by
  intro ε pos
  by_contra bad
  have often := not_eventually.mp bad
  let d := min r ε/2
  have dp : 0 < d := half_pos (lt_min hr pos)
  have dr : d < r := (half_lt_self (lt_min hr pos)).trans_le (min_le_left ..)
  have de : d < ε := (half_lt_self (lt_min hr pos)).trans_le (min_le_right ..)
  have win {s : ℝ} (hs : s ∈ Icc (-d) d) : s ∈ Ioo (-r) r :=
    ⟨(neg_lt_neg dr).trans_le hs.1,hs.2.trans_lt dr⟩
  have h0 : (0 : ℝ) ∈ Icc (-d) d := ⟨neg_nonpos.mpr dp.le,dp.le⟩
  have lo : -d ≤ d := neg_le_self dp.le
  have eval (i) (s : ℝ) (hs : s ∈ Icc (-d) d) :
      Tendsto (fun n => F i (line n s)) atTop (𝓝 (F i (x+s • v))) := by
    have h := win hs
    exact (cont i _ (inside s h).1).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨approach s h,(inside s h).2⟩)
  have ident (i : Fin 3) : F i (x+d • v)+F i (x-d • v)=2*F i x := by
    have reach := (eval i d (right_mem_Icc.mpr lo)).add (eval i (-d) (left_mem_Icc.mpr lo))
    have middle := (eval i 0 h0).const_mul 2
    have eq := tendsto_nhds_unique_of_frequently_eq reach middle (by
      apply (often.and_eventually germs).mono
      rintro n ⟨miss,aff⟩
      obtain ⟨a,b,full⟩ := affine_on_interval_of_local lo (f := fun t => F i (line n t))
        (fun t ht => aff t (win ht) (fun e => miss ⟨t,abs_lt.mpr
          ⟨(neg_lt_neg de).trans_le ht.1,ht.2.trans_lt de⟩,e⟩) i)
      rw [full d (right_mem_Icc.mpr lo),full (-d) (left_mem_Icc.mpr lo),full 0 h0]
      ring)
    simpa only [zero_smul,add_zero,neg_smul,← sub_eq_add_neg] using eq
  apply nz (no_common_flat_at_function_extreme ext ⟨d,dp,?_⟩)
  simp only [Finset.sum_apply,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => ident i

/-- Select one extreme point on every approximating line, with parameter
converging to the desired coordinate. No closedness of the extreme set
off the individual lines is needed. -/
theorem select_nearby_line_parameters {T : ℕ → Set ℝ} (ne : ∀ n, (T n).Nonempty)
    (close : ∀ ε > 0, ∀ᶠ n in atTop, ∃ s ∈ T n, |s| < ε) :
    ∃ s : ℕ → ℝ, (∀ n, s n ∈ T n) ∧ Tendsto s atTop (𝓝 0) := by
  let d (n : ℕ) := infDist 0 (T n)
  have lim : Tendsto d atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε pos
    filter_upwards [close ε pos] with n good
    obtain ⟨s,mem,small⟩ := good
    rw [Real.dist_eq,sub_zero,abs_of_nonneg infDist_nonneg]
    apply (infDist_lt_iff (ne n)).mpr
    exact ⟨s,mem,by simpa [Real.dist_eq] using small⟩
  have powPos (n : ℕ) : 0 < (1/2 : ℝ)^n := by positivity
  choose s mem bound using fun n => (infDist_lt_iff (ne n)).mp
    (show d n < d n+(1/2 : ℝ)^n by linarith [powPos n])
  refine ⟨s,mem,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  have hi := lim.add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num))
  filter_upwards [hi.eventually_lt_const (by simpa using pos : (0:ℝ)+0 < ε)] with n hn
  rw [dist_comm (s n) 0]
  exact (bound n).trans hn

end AFEquality.Parabolic
