/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MixedVolume
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Hausdorff continuity of Euclidean volume and its polarization, including at flat bodies. -/

noncomputable section

namespace AFEquality

open Set Filter Metric MeasureTheory
open scoped Topology Pointwise

variable {n : ℕ}

private def radiusBall (r : ℝ) (hr : 0 ≤ r) : Body n :=
  ⟨closedBall 0 r, convex_closedBall _ _, isCompact_closedBall _ _,
    ⟨0, mem_closedBall_self hr⟩⟩

private theorem nearby_point {K L : Body n} {r : ℝ} (hd : dist K L < r)
    {x : Space n} (hx : x ∈ K) : ∃ y ∈ L, dist x y < r :=
  exists_dist_lt_of_hausdorffDist_lt hx hd ConvexBody.hausdorffEDist_ne_top

private theorem le_add_ball_of_dist_lt {K L : Body n} {r : ℝ} (hd : dist K L < r) :
    K ≤ L + radiusBall r (dist_nonneg.trans hd.le) := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := nearby_point hd hx
  exact ⟨y, hy, x-y, mem_closedBall_zero_iff.mpr (by simpa [dist_eq_norm] using hxy.le),
    by abel_nf⟩

private theorem cancel_common_body {K L Q : Body n} (hinc : K + Q ≤ L + Q) : K ≤ L := by
  intro x hx
  apply (mem_iff_le_support L x).mpr
  intro l
  have he : support (K+Q) l ≤ support (L+Q) l :=
    (support_le _ _).mpr fun y hy => le_support _ l (hinc hy)
  simp only [support_add, add_le_add_iff_right] at he
  exact (le_support _ l hx).trans he

/-- An interior point stays in every sufficiently close convex body. -/
theorem eventually_mem_of_interior {K : Body n} {x : Space n} (hx : x ∈ interior (K : Set _)) :
    ∀ᶠ L in 𝓝 K, x ∈ L := by
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  filter_upwards [ball_mem_nhds K hr] with L hL
  have hd : dist K L < r := (dist_comm L K) ▸ hL
  let Q : Body n := radiusBall r hr.le
  have hsub : pointBody x + Q ≤ K := by
    rintro _ ⟨_, ha, b, hb, rfl⟩
    change _ ∈ ({x} : Set (Space n)) at ha
    obtain rfl := mem_singleton_iff.mp ha
    apply hball
    simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using
      (mem_closedBall_zero_iff.mp hb)
  exact cancel_common_body (hsub.trans (le_add_ball_of_dist_lt hd))
    (show x ∈ pointBody x from rfl)

private theorem eventually_notMem {K : Body n} {x : Space n} (hx : x ∉ K) :
    ∀ᶠ L in 𝓝 K, x ∉ L := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp K.isClosed.isOpen_compl x hx
  filter_upwards [ball_mem_nhds K hr] with L hL hxL
  obtain ⟨y, hy, hxy⟩ := nearby_point hL hxL
  exact hball (by simpa [dist_comm] using hxy : y ∈ ball x r) hy

/-- Continuity of Lebesgue volume on all nonempty compact convex sets in the Hausdorff metric. -/
theorem continuous_bodyVolume (n : ℕ) : Continuous (bodyVolume (n := n)) := by
  classical
  rw [continuous_iff_continuousAt]
  intro K
  let Q : Body n := radiusBall 1 zero_le_one
  let B := (↑(K + Q) : Set (Space n))
  let ind (L : Body n) := (↑L : Set (Space n)).indicator (1 : Space n → ℝ)
  have hvol (L : Body n) : (∫ x, ind L x) = bodyVolume L := integral_indicator_one L.isClosed.measurableSet
  change Tendsto (fun L => bodyVolume L) (𝓝 K) (𝓝 (bodyVolume K))
  simp_rw [← hvol]
  apply tendsto_integral_filter_of_dominated_convergence (B.indicator (1 : Space n → ℝ))
  · exact .of_forall fun L => (measurable_one.indicator L.isClosed.measurableSet).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds K zero_lt_one] with L hL
    have hs : L ≤ K + Q := le_add_ball_of_dist_lt hL
    exact .of_forall fun x => by
      by_cases hx : x ∈ L
      · simp [ind, hx, show x ∈ B from hs hx]
      · by_cases hB : x ∈ B <;> simp [ind, hx, hB]
  · exact (integrableOn_const (K + Q).isCompact.measure_ne_top).integrable_indicator (K+Q).isClosed.measurableSet
  · have hfr : ∀ᵐ x ∂(volume : Measure (Space n)), x ∉ frontier (K : Set _) :=
      compl_mem_ae_iff.mpr (K.convex.addHaar_frontier volume)
    filter_upwards [hfr] with x hx
    apply tendsto_const_nhds.congr'
    by_cases hm : x ∈ K
    · have hi : x ∈ interior (K : Set _) := by
        by_contra hc
        exact hx ⟨subset_closure hm, hc⟩
      filter_upwards [eventually_mem_of_interior hi] with L hL
      simp [ind, hm, hL]
    · filter_upwards [eventually_notMem hm] with L hL
      simp [ind, hm, hL]

private theorem nearby_sum {K L K' L' : Body n} {r : ℝ} (hK : dist K K' < r)
    (hL : dist L L' < r) {x : Space n} (hx : x ∈ K + L) :
    ∃ y ∈ K' + L', dist x y ≤ r+r := by
  rcases hx with ⟨a, ha, b, hb, rfl⟩
  obtain ⟨a', ha', haa⟩ := nearby_point hK ha
  obtain ⟨b', hb', hbb⟩ := nearby_point hL hb
  exact ⟨a'+b', Set.add_mem_add ha' hb', (dist_add_add_le ..).trans (add_le_add haa.le hbb.le)⟩

theorem continuous_body_add (n : ℕ) :
    Continuous fun p : Body n × Body n => p.1 + p.2 := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε/3, by positivity, fun q hq => ?_⟩
  have h := max_lt_iff.mp (show max (dist q.1 p.1) (dist q.2 p.2) < ε/3 from hq)
  apply lt_of_le_of_lt (b := ε/3+ε/3) _ (by linarith)
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · exact fun _ hx => nearby_sum h.1 h.2 hx
  · exact fun _ hx => nearby_sum (by simpa only [dist_comm p.1 q.1] using h.1) (by simpa only [dist_comm p.2 q.2] using h.2) hx

private theorem continuous_differences {X : Type*} [TopologicalSpace X]
    (k : ℕ) (C : Fin k → X → Body n) (hc : ∀ i, Continuous (C i))
    (K : X → Body n) (hK : Continuous K) :
    Continuous fun x => volumeDifferences (List.ofFn (fun i => C i x)) (K x) := by
  induction k generalizing K with
  | zero => simpa [volumeDifferences, Function.comp_def] using (continuous_bodyVolume n).comp hK
  | succ k ih =>
    simp only [List.ofFn_succ, volumeDifferences, List.foldr_cons, fwdDiff]
    exact (ih (fun i => C i.succ) (fun i => hc i.succ) _
      ((continuous_body_add n).comp (hK.prodMk (hc 0)))).sub
      (ih (fun i => C i.succ) (fun i => hc i.succ) K hK)

/-- The mixed volume is jointly continuous for the product of the Hausdorff topologies. -/
theorem continuous_mixedVolume (n : ℕ) : Continuous (mixedVolume (n := n)) :=
  (continuous_differences (X := Fin n → Body n) n (fun i C => C i) continuous_apply (fun _ => 0) continuous_const).div_const _

end AFEquality
