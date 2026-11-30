/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SegmentErosion
import AFEquality.SegmentInequality
import AFEquality.Sufficiency

/-! Testing a one-sided erosion against the canonical mixed area measure.
This is a bounded-convergence argument. -/

noncomputable section
namespace AFEquality
open Set Metric MeasureTheory Filter
open scoped Topology RealInnerProductSpace

theorem support_segment_zero {n : ℕ} (w : Space n) (u : Sphere n) :
    sphereSupport (segmentBody 0 w) u = max 0 ⟪u.val,w⟫ := by
  apply le_antisymm
  · apply (support_le _ (innerSL ℝ u.val)).mpr
    rintro y ⟨a,b,ha,hb,sum,rfl⟩
    change ⟪u.val,a • (0 : Space n)+b • w⟫ ≤ _
    rw [smul_zero,zero_add,real_inner_smul_right]
    calc
      _ ≤ a*max 0 ⟪u.val,w⟫ + b*max 0 ⟪u.val,w⟫ := by
        linarith only [mul_nonneg ha (le_max_left 0 ⟪u.val,w⟫),
          mul_le_mul_of_nonneg_left (le_max_right 0 ⟪u.val,w⟫) hb]
      _ = _ := by rw [← add_mul,sum,one_mul]
  · apply max_le
    · have h : ⟪u.val,(0 : Space n)⟫ ≤ sphereSupport (segmentBody 0 w) u :=
        le_support (segmentBody 0 w) (innerSL ℝ u.val) (left_mem_segment ℝ _ _)
      simpa using h
    · exact le_support (segmentBody 0 w) (innerSL ℝ u.val) (right_mem_segment ℝ _ _)

theorem erosion_integral_derivative {n : ℕ} (K : Body n) {c : Space n} (hc : c ∈ interior (K : Set _))
    (w : Sphere n) (μ : FiniteMeasure (Sphere n))
    (sides : ∀ u : Sphere n, ∃ x ∈ exposedFace K u.val,
      (∀ v : Sphere n, ⟪v.val,x⟫ = sphereSupport K v → 0 ≤ ⟪v.val,w.val⟫) ∨
      (∀ v : Sphere n, ⟪v.val,x⟫ = sphereSupport K v → ⟪v.val,w.val⟫ ≤ 0)) :
    Tendsto (fun t : ℝ => ∫ u, (sphereSupport (segmentErosion K (t • w.val)) u-sphereSupport K u)/t ∂μ)
      (𝓝[>] 0) (𝓝 (-(∫ u, sphereSupport (segmentBody 0 w.val) u ∂μ))) := by
  obtain ⟨ρ,hρ,ball⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  let B := (‖sphereSupport K‖+‖c‖)/ρ
  have b0 : 0 ≤ B := by dsimp [B]; positivity
  rw [← integral_neg]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
  · exact Eventually.of_forall fun t =>
      (((sphereSupport _).continuous.sub (sphereSupport K).continuous).div_const t).aestronglyMeasurable
  · filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0),
      ((eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds)] with t tp ts
    apply Eventually.of_forall
    intro u
    obtain ⟨low,hi⟩ := segmentErosion_quotient_bounds K c hρ ball w u tp ts.le
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨by simpa only [B,neg_div] using low,hi.trans ((neg_nonpos.mpr (le_max_left ..)).trans b0)⟩
  · exact integrable_const _
  · apply Eventually.of_forall
    intro u
    obtain ⟨x,hx,side⟩ := sides u
    rw [support_segment_zero]
    exact segmentErosion_support_derivative K hc w u x hx side

/-- A nonnegative difference of support functions vanishing on the mixed
support of an erodible body also vanishes on the segment support. -/
theorem area_contact_transfers_to_segment {m : ℕ} (C : Fin m → Body (m+2)) (K P Q : Body (m+2))
    {c : Space (m+2)} (hc : c ∈ interior (K : Set _)) (w : Sphere (m+2))
    (sides : ∀ u : Sphere (m+2), ∃ x ∈ exposedFace K u.val,
      (∀ v : Sphere (m+2), ⟪v.val,x⟫ = sphereSupport K v → 0 ≤ ⟪v.val,w.val⟫) ∨
      (∀ v : Sphere (m+2), ⟪v.val,x⟫ = sphereSupport K v → ⟪v.val,w.val⟫ ≤ 0))
    (major : ∀ u, sphereSupport Q u ≤ sphereSupport P u)
    (equal : EqOn (sphereSupport P) (sphereSupport Q) (mixedAreaMeasure (Fin.cons K C) : Measure _).support) :
    EqOn (sphereSupport P) (sphereSupport Q)
      (mixedAreaMeasure (Fin.cons (segmentBody 0 w.val) C) : Measure _).support := by
  let ν (L : Body (m+2)) := mixedAreaMeasure (Fin.cons L C)
  let μ (L : Body (m+2)) := (ν L).toMeasure
  let T := segmentBody 0 w.val
  let val (A L : Body (m+2)) := ∫ u, sphereSupport A u ∂μ L
  have rep (L) : IsMixedAreaMeasure (Fin.cons L C) (μ L) := mixedAreaMeasure_represents _
  have integ (A L) : Integrable (sphereSupport A) (μ L) := (sphereSupport A).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have swap (A L) : val A L=val L A := area_reciprocity μ rep A L
  have pk : val K P=val K Q := by
    rw [swap K P,swap K Q]
    exact integral_congr_ae (mem_of_superset Measure.support_mem_ae (fun _ h => equal h))
  have order (A) : val A Q ≤ val A P := by
    rw [swap A Q,swap A P]
    exact integral_mono (integ Q A) (integ P A) major
  let e (t : ℝ) := segmentErosion K (t • w.val)
  have lim (A) : Tendsto (fun t : ℝ => (val (e t) A-val K A)/t) (𝓝[>] 0) (𝓝 (-val T A)) := by
    have h := erosion_integral_derivative K hc w (ν A) sides
    convert h using 1
    funext t
    rw [integral_div,integral_sub (integ (e t) A) (integ K A)]
  have le : -val T Q ≤ -val T P := le_of_tendsto_of_tendsto (lim Q) (lim P) (by
    filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)] with t ht
    rw [pk]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (order (e t)) _) ht.le)
  have same : val P T=val Q T := by rw [swap P T,swap Q T]; linarith [order T]
  let f := sphereSupport P-sphereSupport Q
  have zero : ∫ u, f u ∂μ T = 0 := by
    change (∫ u, sphereSupport P u-sphereSupport Q u ∂μ T)=0
    rw [integral_sub (integ P T) (integ Q T)]
    exact sub_eq_zero.mpr same
  have ae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun u => sub_nonneg.mpr (major u))
    ((integ P T).sub (integ Q T))).mp zero
  have on := Measure.support_subset_of_isClosed (μ := μ T) (isClosed_eq f.continuous continuous_const) ae
  exact fun _ hu => sub_eq_zero.mp (on hu)

end AFEquality
