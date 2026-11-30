/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.KuhnParity
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The level sets of the separators, in cube coordinates. -/

noncomputable section

namespace AFEquality.Separator

open Set Metric
open Cubical

variable {m : ℕ} {V : Type*} [TopologicalSpace V]

/-- The points at which the separator takes its prescribed value in every fiber. -/
def level (G : Fin m → Set ((Fin m → ℝ) × V)) (ξ : Fin m → V → ℝ) (c : Fin m → ℝ) :
    Set (Fin m → ℝ) :=
  {x ∈ cube (Fin m) | ∀ i, ∃ p, (x,p) ∈ G i ∧ ξ i p = c i}

private def projected (G : Set ((Fin m → ℝ) × V)) (ξ : V → ℝ) (s : Set ℝ) :=
  Prod.fst '' (G ∩ (fun z => ξ z.2) ⁻¹' s)

private theorem mem_projected {G : Set ((Fin m → ℝ) × V)} {ξ : V → ℝ}
    {s : Set ℝ} {x : Fin m → ℝ} :
    x ∈ projected G ξ s ↔ ∃ p, (x,p) ∈ G ∧ ξ p ∈ s := by
  constructor
  · rintro ⟨⟨x,p⟩,⟨h,h'⟩,rfl⟩
    exact ⟨p,h,h'⟩
  · rintro ⟨p,h,h'⟩
    exact ⟨(x,p),⟨h,h'⟩,rfl⟩

private theorem compact_projected {G : Set ((Fin m → ℝ) × V)} (hG : IsCompact G)
    {ξ : V → ℝ} (hξ : Continuous ξ) {s : Set ℝ} (hs : IsClosed s) :
    IsCompact (projected G ξ s) :=
  (hG.inter_right (hs.preimage (hξ.comp continuous_snd))).image continuous_fst

theorem level_compact (G : Fin m → Set ((Fin m → ℝ) × V)) (hg : ∀ i, IsCompact (G i))
    (ξ : Fin m → V → ℝ) (hξ : ∀ i, Continuous (ξ i)) (c : Fin m → ℝ) :
    IsCompact (level G ξ c) := by
  have eq : level G ξ c = cube (Fin m) ∩ ⋂ i, projected (G i) (ξ i) {c i} := by
    ext x
    simp only [level,mem_setOf_eq,mem_inter_iff,mem_iInter,mem_projected,mem_singleton_iff]
  rw [eq]
  exact isCompact_Icc.inter_right (isClosed_iInter fun i =>
    (compact_projected (hg i) (hξ i) (isClosed_singleton (x := c i))).isClosed)

/-- A continuous map on each nonempty connected fiber attains every simultaneous intermediate
value when its two opposite boundary values are prescribed on the corresponding cube faces. -/
theorem level_nonempty (G : Fin m → Set ((Fin m → ℝ) × V)) (hg : ∀ i, IsCompact (G i))
    (hne : ∀ i x, x ∈ cube (Fin m) → ∃ p, (x,p) ∈ G i)
    (hc : ∀ i x, x ∈ cube (Fin m) → IsPreconnected {p | (x,p) ∈ G i})
    (ξ : Fin m → V → ℝ) (hξ : ∀ i, Continuous (ξ i))
    (lo : ∀ i x, x ∈ cube (Fin m) → x i = -1 → ∀ p, (x,p) ∈ G i → ξ i p = 0)
    (hi : ∀ i x, x ∈ cube (Fin m) → x i = 1 → ∀ p, (x,p) ∈ G i → ξ i p = 1)
    (c : Fin m → ℝ) (hci : ∀ i, c i ∈ Ioo (0:ℝ) 1) : (level G ξ c).Nonempty := by
  let A (i) := projected (G i) (ξ i) (Iic (c i))
  let B (i) := projected (G i) (ξ i) (Ici (c i))
  have low (i x) (hx : x ∈ cube (Fin m)) (hf : x i = -1) : x ∈ A i := by
    obtain ⟨p,hp⟩ := hne i x hx
    exact mem_projected.mpr ⟨p,hp,(lo i x hx hf p hp).trans_le (hci i).1.le⟩
  have high (i x) (hx : x ∈ cube (Fin m)) (hf : x i = 1) : x ∈ B i := by
    obtain ⟨p,hp⟩ := hne i x hx
    exact mem_projected.mpr ⟨p,hp,(hci i).2.le.trans_eq (hi i x hx hf p hp).symm⟩
  have hminus : (-1 : Fin m → ℝ) ∈ cube (Fin m) :=
    mem_cube.mpr fun i => ⟨le_rfl,by change (-1:ℝ) ≤ 1; norm_num⟩
  have hplus : (1 : Fin m → ℝ) ∈ cube (Fin m) :=
    mem_cube.mpr fun i => ⟨by change (-1:ℝ) ≤ 1; norm_num,le_rfl⟩
  let f (x : Fin m → ℝ) (i : Fin m) := infDist x (A i) - infDist x (B i)
  obtain ⟨x,hx,hzero⟩ := poincareMiranda_fin m f
    ((continuous_pi fun i => (continuous_infDist_pt (A i)).sub (continuous_infDist_pt (B i))).continuousOn)
    (by
      intro i x hx hf
      change infDist x (A i) - infDist x (B i) ≤ 0
      rw [infDist_zero_of_mem (low i x hx hf)]
      exact sub_nonpos.mpr infDist_nonneg)
    (by
      intro i x hx hf
      change 0 ≤ infDist x (A i) - infDist x (B i)
      rw [infDist_zero_of_mem (high i x hx hf),sub_zero]
      exact infDist_nonneg)
  refine ⟨x,hx,fun i => ?_⟩
  obtain ⟨p,hp⟩ := hne i x hx
  have d : infDist x (A i) = infDist x (B i) := sub_eq_zero.mp (hzero i)
  have za : x ∈ A i ∧ x ∈ B i := by
    rcases le_total (ξ i p) (c i) with h | h
    · have ha : x ∈ A i := mem_projected.mpr ⟨p,hp,h⟩
      refine ⟨ha,?_⟩
      exact ((compact_projected (hg i) (hξ i) isClosed_Ici).isClosed.mem_iff_infDist_zero
        ⟨_,high i 1 hplus rfl⟩).mpr (d.symm.trans (infDist_zero_of_mem ha))
    · have hb : x ∈ B i := mem_projected.mpr ⟨p,hp,h⟩
      refine ⟨?_,hb⟩
      exact ((compact_projected (hg i) (hξ i) isClosed_Iic).isClosed.mem_iff_infDist_zero
        ⟨_,low i (-1) hminus rfl⟩).mpr (d.trans (infDist_zero_of_mem hb))
  obtain ⟨a,ha,hal⟩ := mem_projected.mp za.1
  obtain ⟨b,hb,hbl⟩ := mem_projected.mp za.2
  exact (hc i x hx).intermediate_value ha hb (hξ i).continuousOn ⟨hal,hbl⟩

theorem level_strict_coordinates (G : Fin m → Set ((Fin m → ℝ) × V)) (ξ : Fin m → V → ℝ)
    (lo : ∀ i x, x ∈ cube (Fin m) → x i = -1 → ∀ p, (x,p) ∈ G i → ξ i p = 0)
    (hi : ∀ i x, x ∈ cube (Fin m) → x i = 1 → ∀ p, (x,p) ∈ G i → ξ i p = 1)
    {c x : Fin m → ℝ} (hc : ∀ i, c i ∈ Ioo (0:ℝ) 1) (hx : x ∈ level G ξ c) :
    ∀ i, x i ∈ Ioo (-1:ℝ) 1 := by
  intro i
  obtain ⟨p,hp,he⟩ := hx.2 i
  obtain ⟨hl,hr⟩ := mem_cube.mp hx.1 i
  exact ⟨hl.lt_of_ne fun h => (hc i).1.ne ((lo i x hx.1 h.symm p hp).symm.trans he),
    hr.lt_of_ne fun h => (hc i).2.ne (he.symm.trans (hi i x hx.1 h p hp))⟩

theorem extreme_level {G : Fin m → Set ((Fin m → ℝ) × V)} {ξ : Fin m → V → ℝ} {c : Fin m → ℝ}
    (hn : (level G ξ c).Nonempty) (hk : IsCompact (level G ξ c)) :
    ((convexHull ℝ (level G ξ c)).extremePoints ℝ).Nonempty ∧
      (convexHull ℝ (level G ξ c)).extremePoints ℝ ⊆ level G ξ c := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm
  obtain ⟨x,hx,hmax⟩ := hk.exists_isMaxOn hn L.continuous.norm.continuousOn
  let B : Set (EuclideanSpace ℝ (Fin m)) := closedBall 0 ‖L x‖
  have hsub : convexHull ℝ (level G ξ c) ⊆ L ⁻¹' B :=
    convexHull_min (fun y hy => mem_closedBall_zero_iff.mpr (hmax hy))
      ((convex_closedBall (0 : EuclideanSpace ℝ (Fin m)) ‖L x‖).linear_preimage L.toLinearMap)
  refine ⟨⟨x,subset_convexHull ℝ _ hx,?_⟩,extremePoints_convexHull_subset⟩
  intro a ha b hb hab
  apply L.injective
  by_cases hz : ‖L x‖ = 0
  · have ha' := mem_closedBall_zero_iff.mp (hsub ha)
    rw [hz] at ha'
    exact (norm_le_zero_iff.mp ha').trans (norm_eq_zero.mp hz).symm
  · have he : L x ∈ B.extremePoints ℝ :=
      StrictConvexSpace.sphere_subset_extremePoints_closedBall _ hz
        (mem_sphere_zero_iff_norm.mpr rfl)
    apply he.2 (hsub ha) (hsub hb)
    obtain ⟨s,t,hs,ht,hsum,hx⟩ := hab
    exact ⟨s,t,hs,ht,hsum,by rw [← hx,map_add,map_smul,map_smul]⟩

end AFEquality.Separator
