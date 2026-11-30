/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapHeightRatio
import AFEquality.RulingGapStripCoverage

/-! The uniformly small continuous graph for the
quadrics in their original affine monomial coordinates. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter
open scoped Topology

private theorem quadratic_smul (s : ℝ) (c : Fin 10 → ℝ) (x : Space 3) :
    affineQuadratic (s • c) x=s*affineQuadratic c x := by dsimp [affineQuadratic]; ring

/-- Every sufficiently late quadric has a unique continuous graph in the
fixed vertical window. Its height is uniformly smaller than the prescribed
ε across the compact rectangle. No root function is supplied as an input. -/
theorem continuous_strip_graphs_of_coefficient_limit {K : Set (ℝ×ℝ)} (compact : IsCompact K)
    {c : ℕ → Fin 10 → ℝ} {q : Fin 10 → ℝ} (cv : Tendsto c atTop (𝓝 q)) (nonzero : q≠0)
    {u v l h : ℝ} (uv : u<v) (lh : l<h) (vanish : ∀ s ∈ Ioo u v, ∀ t ∈ Ioo l h, affineQuadratic q (gridPoint s t)=0)
    {H ε : ℝ} (hH : 0<H) (hε : 0<ε) :
    ∀ᶠ n in atTop, ∃ η : C(K,ℝ), ∀ z : K, |η z| < ε ∧ η z ∈ Ioo (-H) H ∧
      ∀ θ ∈ Icc (-H) H, affineQuadratic (c n) (xyz z.val.1 z.val.2 (z.val.1*z.val.2+θ))=0 ↔ θ=η z := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  obtain ⟨q₃,global⟩ := quadratic_on_ruled_patch_is_height nonzero uv lh vanish
  obtain ⟨_,_,_,_,_,q₆,_,q₈,q₉⟩ := quadric_coefficients_of_graph_patch uv lh vanish
  let scale := (q 3)⁻¹
  let coeff := fun n => scale • c n
  let q' := scale • q
  have scaled : Tendsto coeff atTop (𝓝 q') := cv.const_smul scale
  let base (C : Fin 10 → ℝ) (z : K) := affineQuadratic C (gridPoint z.val.1 z.val.2)
  let slope (C : Fin 10 → ℝ) (z : K) := verticalCoefficient C z.val.1 z.val.2-2*|C 9| * H
  have cc : Continuous ↿base := by simp only [base,affineQuadratic,gridPoint,xyz_first,xyz_second,xyz_third]; fun_prop
  have ct : Continuous ↿slope := by unfold slope verticalCoefficient; fun_prop
  have base0 (z : K) : base q' z=0 := by
    dsimp only [base,q']
    rw [quadratic_smul,global]
    simp [height,gridPoint]
  have slope1 (z : K) : slope q' z=1 := by
    simp [slope,q',scale,verticalCoefficient,q₆,q₈,q₉,q₃]
  let δ := min (H/2) (ε/2)
  have pos : 0<δ := lt_min (half_pos hH) (half_pos hε)
  have first := scaled (Metric.tendstoUniformly_iff.mp (Continuous.tendstoUniformly base cc q') δ pos)
  have second := scaled (Metric.tendstoUniformly_iff.mp (Continuous.tendstoUniformly slope ct q') (1/2) (by norm_num))
  filter_upwards [first,second] with n low near
  have small (z : K) : |base (coeff n) z|<δ := by
    simpa only [base0,Real.dist_eq,zero_sub,abs_neg] using low z
  have tilt (z : K) : 1/2 ≤ slope (coeff n) z := by
    have q := near z
    rw [slope1,Real.dist_eq] at q
    linarith [le_abs_self (1-slope (coeff n) z)]
  obtain ⟨η,properties⟩ := continuous_strip_height compact (coeff n) hH (m:=1/2) (by norm_num)
    (fun z zk => tilt ⟨z,zk⟩) (fun z zk => (small ⟨z,zk⟩).trans_le (by change min _ _ ≤ _; linarith [min_le_left (H/2) (ε/2)]))
  refine ⟨η,fun z => ⟨?_,(properties z).1,?_⟩⟩
  · have bound := (properties z).2.1
    change |η z| ≤ |base (coeff n) z|/(1/2) at bound
    have tiny := (small z).trans_le (min_le_right (H/2) (ε/2))
    linarith
  · intro θ th
    have roots := (properties z).2.2 θ th
    change affineQuadratic (scale • c n) _=0 ↔ θ=η z at roots
    simpa only [quadratic_smul,mul_eq_zero,or_iff_right (show scale≠0 from inv_ne_zero q₃)] using roots

end AFEquality.Parabolic
