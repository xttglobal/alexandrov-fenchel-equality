/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SlopeContinuity

/-! The lower and upper semicontinuity estimates for the volume of slope
images that enter the passage from polytopes to general bodies in the
chart mass formula. -/

noncomputable section
namespace AFEquality
open Set Filter MeasureTheory Metric
open scoped Topology

def euclideanSlopes {n : ℕ} (φ : Space n → ℝ) (D : Set (Space n)) : Set (Space n) :=
  {p | innerSL ℝ p ∈ subgradientImage univ D φ}

theorem compact_euclideanSlopes {n : ℕ} {φ : Space n → ℝ} (hf : ConvexOn ℝ univ φ)
    {C : Set (Space n)} (hc : IsCompact C) : IsCompact (euclideanSlopes φ C) := by
  let L := InnerProductSpace.toDual ℝ (Space n)
  let G := {z : Space n × (Space n →L[ℝ] ℝ) | z.1 ∈ C ∧ z.2 ∈ subgradOn univ φ z.1}
  have hG : IsCompact G := compact_subgradOn_graph isOpen_univ hc (subset_univ _) hf
  have e : euclideanSlopes φ C = (fun z : Space n × (Space n →L[ℝ] ℝ) => L.symm z.2) '' G := by
    ext p
    constructor
    · rintro ⟨x,hx,hp⟩
      exact ⟨(x,L p),⟨hx,hp⟩,L.symm_apply_apply p⟩
    · rintro ⟨⟨x,q⟩,⟨hx,hq⟩,rfl⟩
      refine ⟨x,hx,?_⟩
      change L (L.symm q) ∈ subgradOn univ φ x
      rwa [L.apply_symm_apply]
  rw [e]
  exact hG.image (L.symm.continuous.comp continuous_snd)

private theorem measure_set_liminf_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (P : ℕ → Set X) :
    μ (liminf P atTop) ≤ liminf (fun j => μ (P j)) atTop := by
  let I (j : ℕ) := ⋂ k ≥ j, P k
  have mono : Monotone I := fun a b hab x hx => mem_iInter₂.mpr fun k hk => mem_iInter₂.mp hx k (hab.trans hk)
  rw [liminf_eq_iSup_iInf_of_nat,liminf_eq_iSup_iInf_of_nat]
  change μ (⋃ j, I j) ≤ _
  rw [mono.measure_iUnion]
  exact iSup_mono fun j => le_iInf fun k => le_iInf fun hk =>
    measure_mono (iInter₂_subset k hk)

private theorem limsup_measure_le_set_limsup {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (P : ℕ → Set X) (hm : ∀ j, MeasurableSet (P j))
    {B : Set X} (hb : μ B ≠ ⊤) (hsub : ∀ j, P j ⊆ B) :
    limsup (fun j => μ (P j)) atTop ≤ μ (limsup P atTop) := by
  let U (j : ℕ) := ⋃ k ≥ j, P k
  have anti : Antitone U := by
    intro a b hab x hx
    obtain ⟨k,hk,hm⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨k,hab.trans hk,hm⟩
  have meas (j : ℕ) : MeasurableSet (U j) := MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hm k
  have fin : μ (U 0) ≠ ⊤ := (measure_mono (iUnion₂_subset fun k _ => hsub k)).trans_lt hb.lt_top |>.ne
  rw [limsup_eq_iInf_iSup_of_nat,limsup_eq_iInf_iSup_of_nat]
  change _ ≤ μ (⋂ j, U j)
  rw [anti.measure_iInter (fun j => (meas j).nullMeasurableSet) ⟨0,fin⟩]
  exact iInf_mono fun j => iSup_le fun k => iSup_le fun hk =>
    measure_mono (fun x (hx : x ∈ P k) => mem_iUnion₂.mpr ⟨k,hk,hx⟩ : P k ⊆ U j)

theorem volume_slopeImage_open_le_liminf {A : Type*} [TopologicalSpace A] {n : ℕ}
    (F : A → Space n → ℝ) (hF : Continuous (Function.uncurry F)) (conv : ∀ a, ConvexOn ℝ univ (F a))
    {a : A} {s : ℕ → A} (ha : Tendsto s atTop (𝓝 a)) {D : Set (Space n)}
    (hd : IsOpen D) (hk : IsCompact (closure D)) :
    volume (euclideanSlopes (F a) D) ≤ liminf (fun j => volume (euclideanSlopes (F (s j)) D)) atTop := by
  apply le_trans _ (measure_set_liminf_le volume (fun j => euclideanSlopes (F (s j)) D))
  apply measure_mono_ae
  filter_upwards [ae_eventually_mem_subgradientImage F hF conv a hd hk] with p hp
  intro h
  exact mem_liminf_iff_eventually_mem.mpr (ha (hp h))

theorem limsup_volume_slopeImage_compact_le {A : Type*} [TopologicalSpace A] {n : ℕ}
    (F : A → Space n → ℝ) (hF : Continuous (Function.uncurry F)) (conv : ∀ a, ConvexOn ℝ univ (F a))
    {a : A} {s : ℕ → A} (ha : Tendsto s atTop (𝓝 a)) {C : Set (Space n)} (hc : IsCompact C)
    {B : Set (Space n)} (hb : volume B ≠ ⊤) (hsub : ∀ j, euclideanSlopes (F (s j)) C ⊆ B) :
    limsup (fun j => volume (euclideanSlopes (F (s j)) C)) atTop ≤ volume (euclideanSlopes (F a) C) := by
  apply (limsup_measure_le_set_limsup volume _ (fun j => (compact_euclideanSlopes (conv (s j)) hc).measurableSet)
    hb hsub).trans
  apply measure_mono
  intro p hp
  by_contra h
  have ho := (isClosed_parameters_subgradientImage F hF hc (innerSL ℝ p)).isOpen_compl
  exact (mem_limsup_iff_frequently_mem.mp hp) (ha (ho.mem_nhds h))

namespace Extrusion

/-- One compact subset of the slope space contains the slopes of every chart
in a Hausdorff-convergent sequence, over the entire chart domain. -/
theorem chart_sequence_slope_bound {n : ℕ} (i : Fin (n+1)) {s : ℕ → Body (n+1)} {K : Body (n+1)}
    (hs : Tendsto s atTop (𝓝 K)) :
    ∃ B : Set (Space n), IsCompact B ∧ ∀ j D, euclideanSlopes (chartFunction i (s j)) D ⊆ B := by
  have cf : Continuous (fun L : Body (n+1) => dist L K) := continuous_id.dist continuous_const
  obtain ⟨T,_,hi⟩ := hs.isCompact_insert_range.exists_isMaxOn (insert_nonempty K (range s)) cf.continuousOn
  obtain ⟨R,hR⟩ := K.isBounded.exists_norm_le
  let B := dropCoordinate i '' closedBall (0 : Space (n+1)) (dist T K+R)
  refine ⟨B,(isCompact_closedBall _ _).image (dropCoordinate i).continuous_of_finiteDimensional,?_⟩
  rintro j D p ⟨x,_,hx⟩
  obtain ⟨z,hz,rfl⟩ := (subgrad_chartFunction_iff i (s j) x p).mp hx
  obtain ⟨y,hy,hnear⟩ := K.isCompact.exists_infDist_eq_dist K.nonempty z
  have hd := infDist_le_hausdorffDist_of_mem hz.1 (ConvexBody.hausdorffEDist_ne_top (K := s j) (L := K))
  rw [hnear,ConvexBody.hausdorffDist_coe] at hd
  have hj : dist (s j) K ≤ dist T K := hi (Or.inr (mem_range_self j))
  refine ⟨z,?_,rfl⟩
  rw [mem_closedBall,dist_zero_right]
  have h := dist_triangle z y 0
  rw [dist_zero_right,dist_zero_right] at h
  exact h.trans (add_le_add (hd.trans hj) (hR y hy))

end Extrusion
end AFEquality
