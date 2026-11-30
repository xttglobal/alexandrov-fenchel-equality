/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallEdgeProduct
import AFEquality.WallEdgeFlux
import Mathlib.Topology.TietzeExtension

/-! Special normal tests detect the tangential second derivative on an edge. -/

noncomputable section
namespace AFEquality.WallEdge
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

private def rightKernel (χ : ℝ → ℝ) := (Ioi (0:ℝ)).indicator (deriv χ)

private theorem kernel_regular {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (sc : HasCompactSupport χ)
    (one : χ =ᶠ[𝓝 0] 1) :
    ContDiff ℝ ∞ (rightKernel χ) ∧ HasCompactSupport (rightKernel χ) := by
  have dχ := (contDiff_infty_iff_deriv.mp hχ).2
  refine ⟨contDiff_iff_contDiffAt.mpr (fun t => ?_),sc.deriv.mono' ?_⟩
  swap
  · intro x hx
    apply subset_tsupport
    contrapose! hx
    simp [rightKernel,Function.mem_support,Set.indicator,hx]
  rcases lt_trichotomy t 0 with lt|rfl|gt
  · apply contDiffAt_const.congr_of_eventuallyEq (f := fun _ : ℝ => (0:ℝ))
    filter_upwards [gt_mem_nhds lt] with x hx using indicator_of_notMem (not_lt.mpr hx.le) _
  · apply contDiffAt_const.congr_of_eventuallyEq (f := fun _ : ℝ => (0:ℝ))
    have d : deriv χ =ᶠ[𝓝 0] (0 : ℝ → ℝ) := by simpa using one.deriv
    filter_upwards [d] with x hx
    by_cases h : x ∈ Ioi (0:ℝ) <;> simp [rightKernel,h,hx]
  · apply dχ.contDiffAt.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds gt] with x hx using indicator_of_mem hx _

/-- Uniform support of the rescaled normal cutoff over a fixed compact
set on the edge. -/
private theorem thin_support {a b : ℝ → ℝ} (sa : HasCompactSupport a) (sb : HasCompactSupport b)
    {O : Set (Space 2)} (ho : IsOpen O) (inside : ∀ s ∈ tsupport a, point s 0 ∈ O) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, HasCompactSupport (fun t : ℝ => b (t/r)) ∧
      ∀ s ∈ tsupport a, ∀ t ∈ tsupport (fun v : ℝ => b (v/r)), point s t ∈ O := by
  let base := (fun s : ℝ => point s 0) '' tsupport a
  have kb : IsCompact base := sa.image (continuous_point.comp (continuous_id.prodMk continuous_const))
  obtain ⟨δ,hδ,incl⟩ := kb.exists_cthickening_subset_open ho (image_subset_iff.mpr inside)
  obtain ⟨R,pos,Rb⟩ := sb.isBounded.subset_closedBall_lt 0 0
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),
    (gt_mem_nhds (div_pos hδ pos)).filter_mono nhdsWithin_le_nhds] with r hr hr'
  have supp : tsupport (fun t : ℝ => b (t/r)) ⊆ closedBall 0 (r*R) := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have z := Rb (subset_tsupport b (show y/r ∈ Function.support b from hy))
    rw [mem_closedBall_zero_iff,Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < r from hr)] at z
    rw [mem_closedBall_zero_iff,Real.norm_eq_abs,mul_comm]
    exact (div_le_iff₀ hr).mp z
  refine ⟨(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) supp,?_⟩
  intro s hs t ht
  apply incl
  apply closedBall_subset_cthickening (mem_image_of_mem _ hs) δ
  rw [mem_closedBall,dist_eq_norm]
  have eq : point s t-point s 0 = EuclideanSpace.single 1 t := by simp [point]
  rw [eq]
  simpa using (mem_closedBall_zero_iff.mp (supp ht)).trans ((lt_div_iff₀ pos).mp hr').le

/-- A fixed special test family implies zero second derivative on its
trace, by testing the signed Hessian against the differentiated cutoff. -/
theorem edge_test_pairing {H : Tensor 2} {U : Space 2 → ℝ} {O : Set (Space 2)}
    (ho : IsOpen O) (hh : IsHessianOn H U O) (cu : Continuous U)
    {a χ : ℝ → ℝ} (ca : ContDiff ℝ ∞ a) (sa : HasCompactSupport a)
    (inside : ∀ s ∈ tsupport a, point s 0 ∈ O)
    (cχ : ContDiff ℝ ∞ χ) (sχ : HasCompactSupport χ) (one : χ =ᶠ[𝓝 0] 1)
    (special : ∀ᶠ r : ℝ in 𝓝[>] 0, action (restrict (cofactor H) {x : Space 2 | 0 < x 1}) 1
      (rectTest a (fun t : ℝ => χ (t/r))) = 0) :
    (∫ s, U (point s 0) * deriv (deriv a) s) = 0 := by
  let D := {x : Space 2 | 0 < x 1}
  let m (t : ℝ) := ∫ s, U (point s t)*deriv (deriv a) s
  have da := (contDiff_infty_iff_deriv.mp ca).2
  have dda := (contDiff_infty_iff_deriv.mp da).2
  have cm := continuous_slice_pairing cu dda.continuous sa.deriv.deriv
  let t : Space 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  apply slice_pairing_zero (H 0 1) (EuclideanSpace.proj 0) t
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable t.continuous.measurable
    da.continuous sa.deriv (cχ.of_le (by decide)) sχ one.eq_of_nhds cm
  obtain ⟨cκ,sκ⟩ := kernel_regular cχ sχ one
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),special,thin_support sa sκ ho inside]
    with r hr flux thin
  let k (y : ℝ) := χ (y/r)
  let b (y : ℝ) := rightKernel χ (y/r)/r
  have dk : deriv k = fun y => deriv χ (y/r)/r := by
    funext y
    exact ((cχ.differentiable (by decide) _).hasDerivAt.comp y
      ((hasDerivAt_id y).div_const r)).deriv.trans (by simp only [id_eq]; ring)
  have ck : ContDiff ℝ ∞ k := cχ.comp (contDiff_id.div_const _)
  have cb : ContDiff ℝ ∞ b := (cκ.comp (contDiff_id.div_const _)).div_const _
  obtain ⟨xs,yt⟩ := rectTest_grad a k (ca.differentiable (by decide)) (ck.differentiable (by decide))
  rw [action,Fin.sum_univ_two] at flux
  change (∫ᵛ x in D, partialD 0 (rectTest a k) x ∂•(-(H 0 1))) +
    (∫ᵛ x in D, partialD 1 (rectTest a k) x ∂•(H 0 0)) = 0 at flux
  rw [VectorMeasure.restrict_neg,VectorMeasure.integral_neg_vectorMeasure,xs,yt,dk] at flux
  have zz : D.indicator (rectTest a (fun y => deriv χ (y/r)/r)) = rectTest a b := by
    funext x
    by_cases hx : 0 < x 1
    · simp [D,hx,rectTest,b,rightKernel,div_pos hx hr]
    · simp [D,hx,rectTest,b,rightKernel,not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hx) hr.le)]
  have mD : MeasurableSet D := measurableSet_lt measurable_const t.continuous.measurable
  rw [← VectorMeasure.integral_indicator (μ := H 0 0) mD,zz] at flux
  have sb : tsupport b ⊆ tsupport (fun y => rightKernel χ (y/r)) := by
    apply closure_mono
    intro z hz
    change rightKernel χ (z/r) ≠ 0
    intro h
    exact hz (by simp [b,h])
  have eq := tangent_product_identity hh cu ca cb sa
    (thin.1.of_isClosed_subset (isClosed_tsupport b) sb)
    (fun u hu v hv => thin.2 u hu v (sb hv))
  rw [eq] at flux
  have rescale : (∫ y, b y*m y) = ∫ τ in Ioi 0, deriv χ τ*m (r*τ) := by
    let F (v : ℝ) := rightKernel χ v*m (r*v)
    have id (y : ℝ) : b y*m y = F (y/r)/r := by
      dsimp [b,F]
      rw [mul_div_cancel₀ y (show r ≠ 0 from ne_of_gt hr)]
      ring
    simp_rw [id]
    rw [integral_div,MeasureTheory.Measure.integral_comp_div,abs_of_pos hr,smul_eq_mul,
      mul_div_cancel_left₀ _ hr.ne']
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with v
    by_cases hv : 0 < v <;> simp [F,rightKernel,Set.indicator,hv]
  change (∫ᵛ x in D, rectTest (deriv a) k x ∂•(H 0 1)) = _
  rw [← rescale]
  linarith only [flux]

/-- Affinity from the special normal tests, stated on each compact subinterval of the open edge. -/
theorem secant_of_special_tests {H : Tensor 2} {U : Space 2 → ℝ} {O : Set (Space 2)}
    (ho : IsOpen O) (hh : IsHessianOn H U O) (cu : Continuous U)
    {χ : ℝ → ℝ} (cχ : ContDiff ℝ ∞ χ) (sχ : HasCompactSupport χ) (one : χ =ᶠ[𝓝 0] 1)
    (special : ∀ α : ℝ → ℝ, ContDiff ℝ ∞ α → HasCompactSupport α →
      (∀ s ∈ tsupport α, point s 0 ∈ O) → ∀ᶠ r : ℝ in 𝓝[>] 0,
      action (restrict (cofactor H) {x : Space 2 | 0 < x 1}) 1 (rectTest α (fun t => χ (t/r))) = 0)
    {a b z : ℝ} (inside : ∀ s ∈ Icc a b, point s 0 ∈ O) (hz : z ∈ Icc a b) :
    (b-a)*(U (point z 0)-U (point a 0)) = (z-a)*(U (point b 0)-U (point a 0)) := by
  have cl : Continuous (fun s : ℝ => point s 0) :=
    continuous_point.comp (continuous_id.prodMk continuous_const)
  exact secant_of_weakSecondZero (ho.preimage cl) (cu.comp cl)
    (fun α ca sa inc => edge_test_pairing ho hh cu ca sa inc cχ sχ one (special α ca sa inc))
    inside hz

/-- The open half-plane divergence hypothesis supplies all of the special tests. -/
theorem secant_of_open_halfPlane_normal_row {H : Tensor 2} {U : Space 2 → ℝ} {O : Set (Space 2)}
    (ho : IsOpen O) (hh : IsHessianOn H U O) (cu : Continuous U)
    (div : ∀ f, TestOn O f → action (restrict (cofactor H) {x : Space 2 | 0 < x 1}) 1 f=0)
    {a b z : ℝ} (inside : ∀ s ∈ Icc a b, point s 0 ∈ O) (hz : z ∈ Icc a b) :
    (b-a)*(U (point z 0)-U (point a 0)) = (z-a)*(U (point b 0)-U (point a 0)) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  apply secant_of_special_tests ho hh cu χ.contDiff χ.hasCompactSupport
    (χ.eventuallyEq_one_of_mem_ball (mem_ball_self χ.rIn_pos)) _ inside hz
  intro α cα sα inc
  filter_upwards [thin_support sα χ.hasCompactSupport ho inc] with r h
  exact div _ (rectTest_testOn cα (χ.contDiff.comp (contDiff_id.div_const _)) sα h.1 h.2)

/-- The open-half-plane edge lemma for a convex function defined only in
the open window. A continuous extension on a compact neighborhood of the
chosen subinterval suffices to apply the distributional argument. -/
theorem convex_secant_of_normal_row {H : Tensor 2} {U : Space 2 → ℝ} {O : Set (Space 2)}
    (ho : IsOpen O) (hh : IsHessianOn H U O) (cv : ConvexOn ℝ O U)
    (div : ∀ f, TestOn O f → action (restrict (cofactor H) {x : Space 2 | 0 < x 1}) 1 f=0)
    {a b z : ℝ} (inside : ∀ s ∈ Icc a b, point s 0 ∈ O) (hz : z ∈ Icc a b) :
    (b-a)*(U (point z 0)-U (point a 0)) = (z-a)*(U (point b 0)-U (point a 0)) := by
  let l (s : ℝ) := point s 0
  have cl : Continuous l := continuous_point.comp (continuous_id.prodMk continuous_const)
  obtain ⟨K,kK,neigh,KO⟩ := exists_compact_between (isCompact_Icc.image cl) ho
    (image_subset_iff.mpr inside)
  let g : C(K,ℝ) := ⟨_,continuousOn_iff_continuous_restrict.mp ((cv.continuousOn ho).mono KO)⟩
  obtain ⟨G,hG⟩ := g.exists_restrict_eq kK.isClosed
  have eq (x : Space 2) (hx : x ∈ K) : G x = U x := congrArg (fun h : C(K,ℝ) => h ⟨x,hx⟩) hG
  have sub : interior K ⊆ O := interior_subset.trans KO
  have hGess : IsHessianOn H G (interior K) := by
    intro i j f hf
    rw [hh i j f ⟨hf.1,hf.2.1,hf.2.2.trans sub⟩]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ K
    · rw [eq x hx]
    · have zero := image_eq_zero_of_notMem_tsupport (f := partialD i (partialD j f))
          (fun m => hx (interior_subset (((hf.partialD j).partialD i).2.2 m)))
      simp [zero]
  have hdiv : ∀ f, TestOn (interior K) f →
      action (restrict (cofactor H) {x : Space 2 | 0 < x 1}) 1 f = 0 :=
    fun f hf => div f ⟨hf.1,hf.2.1,hf.2.2.trans sub⟩
  have inc (s : ℝ) (hs : s ∈ Icc a b) : point s 0 ∈ interior K := neigh (mem_image_of_mem l hs)
  have id := secant_of_open_halfPlane_normal_row isOpen_interior hGess G.continuous hdiv inc hz
  rwa [eq _ (interior_subset (inc z hz)),eq _ (interior_subset (inc a ⟨le_rfl,hz.1.trans hz.2⟩)),
    eq _ (interior_subset (inc b ⟨hz.1.trans hz.2,le_rfl⟩))] at id

end AFEquality.WallEdge
