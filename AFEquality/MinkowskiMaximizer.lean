/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SphericalMean
import AFEquality.BlaschkeSelection
import AFEquality.MinkowskiFirst
import AFEquality.CenteredTests

/-! A volume maximizer with prescribed mean support and its mixed-volume optimality inequality. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise
variable {n m : ℕ}

theorem bodyVolume_scale {r : ℝ} (hr : 0 ≤ r) (K : Body n) :
    bodyVolume (r • K) = r^n * bodyVolume K := by
  change (volume (r • (K : Set (Space n)))).toReal = _
  rw [Measure.addHaar_smul_of_nonneg _ hr,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [bodyVolume,measureReal_def,finrank_euclideanSpace]

private theorem contains_translate (K : Body n) {x : Space n} (hx : x ∈ K) :
    (0 : Space n) ∈ K + pointBody (-x) := ⟨x,hx,-x,rfl,add_neg_cancel x⟩

theorem supportMean_pos_of_centered_interior (μ : Measure (Sphere (m+2))) [IsFiniteMeasure μ]
    (center : centeredSpherical μ) (span : spanningSpherical μ) (K : Body (m+2))
    (hi : (0 : Space (m+2)) ∈ interior (K : Set (Space (m+2)))) : 0 < supportMean μ K := by
  obtain ⟨c,hc,bound⟩ := supportMean_coercive μ center span
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  let e : Space (m+2) := EuclideanSpace.single 0 1
  have unit : ‖e‖ = 1 := by simp [e]
  have nn : 0 < r/2 := by positivity
  have norm : ‖(r/2) • e‖ = r/2 := by rw [norm_smul,Real.norm_of_nonneg nn.le,unit,mul_one]
  have mem : (r/2) • e ∈ K := ball (mem_ball_zero_iff.mpr (norm.trans_lt (by linarith)))
  have b := bound K (interior_subset hi) _ mem
  rw [norm] at b
  exact (mul_pos hc nn).trans_le b

private theorem volume_maximizer (μ : Measure (Sphere (m+2))) [IsFiniteMeasure μ]
    (center : centeredSpherical μ) (span : spanningSpherical μ) :
    ∃ K : Body (m+2), 0 ∈ interior (K : Set (Space (m+2))) ∧ 0 < bodyVolume K ∧
      0 < supportMean μ K ∧ ∀ L : Body (m+2), 0 < supportMean μ L →
        supportMean μ K^(m+2) * bodyVolume L ≤ supportMean μ L^(m+2) * bodyVolume K := by
  classical
  obtain ⟨c,hc,bound⟩ := supportMean_coercive μ center span
  let F : Set (Body (m+2)) := {K | (0 : Space (m+2)) ∈ K ∧ supportMean μ K ≤ 1}
  have fc : IsCompact F := by
    apply (isCompact_bodies_subset (isCompact_closedBall (0 : Space (m+2)) (1/c))).of_isClosed_subset
      ((isClosed_bodies_containing 0).inter (isClosed_le (continuous_supportMean μ) continuous_const))
    intro K hK x hx
    rw [mem_closedBall_zero_iff,le_div_iff₀ hc,mul_comm]
    exact (bound K hK.1 x hx).trans hK.2
  let B := ballBody (m+2)
  have centerB : (0 : Space (m+2)) ∈ interior (B : Set (Space (m+2))) :=
    (isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall) (mem_ball_self zero_lt_one)
  have posB := supportMean_pos_of_centered_interior μ center span B centerB
  let t := (supportMean μ B)⁻¹
  have ht : 0 < t := inv_pos.mpr posB
  have bF : t • B ∈ F := by
    refine ⟨?_,?_⟩
    · exact ⟨0,interior_subset centerB,smul_zero _⟩
    · rw [supportMean_scale μ B ht.le,inv_mul_cancel₀ posB.ne']
  obtain ⟨K₀,h₀,max⟩ := fc.exists_isMaxOn ⟨t • B,bF⟩ (continuous_bodyVolume _).continuousOn
  have volB : 0 < bodyVolume B := ENNReal.toReal_pos
    ((measure_mono (ball_subset_closedBall : ball 0 1 ⊆ closedBall (0 : Space (m+2)) 1)).trans_lt'
      (isOpen_ball.measure_pos volume ⟨0,mem_ball_self zero_lt_one⟩)).ne' B.isCompact.measure_lt_top.ne
  have posK : 0 < bodyVolume K₀ := by
    have b : bodyVolume (t • B) ≤ bodyVolume K₀ := max bF
    rw [bodyVolume_scale ht.le] at b
    exact (mul_pos (pow_pos ht _) volB).trans_le b
  have hi : (interior (K₀ : Set (Space (m+2)))).Nonempty := K₀.convex.interior_nonempty_iff_affineSpan_eq_top.mpr
    ((AffineSubspace.direction_eq_top_iff_of_nonempty (K₀.nonempty.mono (subset_affineSpan ℝ _))).mp
      (full_direction_of_volume posK))
  obtain ⟨x,hx⟩ := hi
  let K := K₀+pointBody (-x)
  have zero : (0 : Space (m+2)) ∈ interior (K : Set (Space (m+2))) := by
    have h := mem_interior_body_add (pointBody (-x)) K₀ (show -x ∈ pointBody (-x) by rfl) hx
    simpa [K,add_comm K₀] using h
  have meanK : supportMean μ K = supportMean μ K₀ := supportMean_translate μ center _ _
  have volK : bodyVolume K = bodyVolume K₀ := bodyVolume_add_point _ _
  have kp := supportMean_pos_of_centered_interior μ center span K zero
  refine ⟨K,zero,volK ▸ posK,kp,?_⟩
  intro L lp
  obtain ⟨y,hy⟩ := L.nonempty
  let M := L + pointBody (-y)
  let r := supportMean μ K / supportMean μ L
  have rp : 0 < r := div_pos kp lp
  have ratio : r * supportMean μ L = supportMean μ K := div_mul_cancel₀ _ lp.ne'
  have mem : r • M ∈ F := by
    refine ⟨?_,?_⟩
    · exact ⟨0,contains_translate L hy,smul_zero _⟩
    · rw [supportMean_scale μ M rp.le,supportMean_translate μ center L,ratio,meanK]
      exact h₀.2
  have top : bodyVolume (r • M) ≤ bodyVolume K₀ := max mem
  rw [bodyVolume_scale rp.le,show bodyVolume M = bodyVolume L from bodyVolume_add_point _ _,← volK] at top
  change (supportMean μ K / supportMean μ L)^(m+2) * bodyVolume L ≤ bodyVolume K at top
  rw [div_pow,div_mul_eq_mul_div,(div_le_iff₀ (pow_pos lp _))] at top
  simpa [mul_comm] using top

/-- The optimal body satisfies a mixed-volume inequality against every positive-mean competitor.
Only the usual first Minkowski inequality enters the passage from powers to the first degree. -/
theorem minkowski_maximizer (μ : Measure (Sphere (m+2))) [IsFiniteMeasure μ]
    (center : centeredSpherical μ) (span : spanningSpherical μ) :
    ∃ K : Body (m+2), 0 ∈ interior (K : Set (Space (m+2))) ∧ 0 < bodyVolume K ∧
      0 < supportMean μ K ∧ ∀ L : Body (m+2), 0 < supportMean μ L →
        supportMean μ K * bodyVolume L ≤ supportMean μ L * mixedVolume (Fin.cons K (fun _ : Fin (m+1) => L)) := by
  obtain ⟨K,h0,hv,hm,opt⟩ := volume_maximizer μ center span
  refine ⟨K,h0,hv,hm,?_⟩
  intro L hL
  have nn : 0 ≤ bodyVolume L := ENNReal.toReal_nonneg
  have mx := minkowski_first_inequality K L
  have mono := mul_le_mul_of_nonneg_right (opt L hL) (pow_nonneg nn (m+1))
  have cap := mul_le_mul_of_nonneg_left mx (pow_nonneg hL.le (m+2))
  have pow : (supportMean μ K * bodyVolume L)^(m+2) ≤
      (supportMean μ L * mixedVolume (Fin.cons K (fun _ : Fin (m+1) => L)))^(m+2) := by
    rw [mul_pow,mul_pow,pow_succ (bodyVolume L) (m+1)]
    linarith only [mono,cap]
  exact le_of_pow_le_pow_left₀ (by omega : m+2 ≠ 0)
    (mul_nonneg hL.le (mixedVolume_nonneg_of_area (mixedAreaMeasure_represents _) K)) pow

end AFEquality
