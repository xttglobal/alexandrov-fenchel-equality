/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CompactSlopeCut
import AFEquality.SheetContactVessel
import AFEquality.LocalFlatDirections
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The one-sided slope classes on the original convex chart. -/

noncomputable section
namespace AFEquality.Extrusion.PlaneFlux
open Set Metric Filter MeasureTheory Parabolic MixedChartWindow
open scoped Topology

/-- The slope class of any bounded open core is an increasing union of
compact-slope cuts. Vanishing mixed mass gives divergence on the union. -/
theorem open_core_vessel (W : MixedChartWindow 3) (i : Fin 4) (B : Fin 2 → W.Entry)
    (φ : W.Entry) {D K : Set (Space 3)} (od : IsOpen D) (inside : D ⊆ interior W.region)
    (zero : W.mass i (Fin.cons φ B) D = 0) (ok : IsOpen K) (bk : Bornology.IsBounded K)
    (sub : K ⊆ W.domain) :
    MeasurableSet (contactVessel W.domain K φ.val) ∧ ColumnDivergenceFree D
      (cutTensor (fun v w => W.mixedHessianTensor i B v w) (contactVessel W.domain K φ.val)) := by
  obtain ⟨C,cl,inc,cover,mono⟩ := ok.exists_iUnion_isClosed
  let E (j : ℕ) := contactVessel W.domain (C j) φ.val
  have cp (j) : IsCompact (subgradientImage W.domain (C j) φ.val) :=
    compact_core_slopes W.isOpen φ.property ((isCompact_iff_isClosed_bounded).mpr
      ⟨cl j,bk.subset (inc j)⟩) ((inc j).trans sub)
  have ms (j) : MeasurableSet (E j) := measurable_slopeHit W.isOpen φ.property (cp j)
  have grow : Monotone E := by
    rintro a b ab y ⟨yd,p,py,z,zc,pz⟩
    exact ⟨yd,p,py,z,mono ab zc,pz⟩
  have union : ⋃ j, E j = contactVessel W.domain K φ.val := by
    ext y
    constructor
    · intro hy
      obtain ⟨j,he⟩ := mem_iUnion.mp hy
      obtain ⟨yd,p,py,z,zc,pz⟩ := he
      exact ⟨yd,p,py,z,inc j zc,pz⟩
    · rintro ⟨yd,p,py,z,zk,pz⟩
      obtain ⟨j,zc⟩ := mem_iUnion.mp (cover.symm ▸ zk)
      exact mem_iUnion.mpr ⟨j,yd,p,py,z,zc,pz⟩
  rw [← union]
  refine ⟨MeasurableSet.iUnion ms,?_⟩
  intro f cf hf supp b
  apply (W.cut_column_trace i B (MeasurableSet.iUnion ms) f cf hf b).trans
  have z (j) : (∫ x in E j, W.rowFlux i B f b x ∂W.traceMass i B) = 0 :=
    (W.cut_column_trace i B (ms j) f cf hf b).symm.trans
      (W.compact_slope_cut_divergence i B φ od inside zero _ (cp j) f cf hf supp b)
  have lim := tendsto_setIntegral_of_monotone ms grow
    ((W.rowFlux_bounded i B cf hf b).integrable (W.traceMass i B)).integrableOn
  simp only [z] at lim
  exact tendsto_nhds_unique lim tendsto_const_nhds

/-- A common slope across two strict half-spaces gives a two-sided
direction of affinity through a point of the separating plane. -/
theorem no_crossing {Ω U : Set (Space 3)} {φ : Space 3 → ℝ} (cv : ConvexOn ℝ Ω φ)
    (cu : Convex ℝ U) (sub : U ⊆ Ω) (L : Space 3 →L[ℝ] ℝ) (h : ℝ)
    (tangent : ∀ z ∈ U, L z = h → ∀ d ∈ flatDirectionsOn Ω φ z, L d=0)
    {x y : Space 3} (xu : x ∈ U) (yu : y ∈ U) (xn : L x < h) (yp : h < L y)
    {p : Space 3 →L[ℝ] ℝ} (px : p ∈ subgradOn Ω φ x) (py : p ∈ subgradOn Ω φ y) : False := by
  let z := AffineMap.lineMap (k:=ℝ) x y
  have cz : Continuous z := z.continuous_of_finiteDimensional
  obtain ⟨t,ht,level⟩ := intermediate_value_Ioo (a:=(0:ℝ)) (b:=1) zero_le_one
    (L.continuous.comp cz).continuousOn (show h ∈ Ioo (L (z 0)) (L (z 1)) by simpa [z] using And.intro xn yp)
  have zU := cu.segment_subset xu yu (lineMap_mem_segment ℝ x y (Ioo_subset_Icc_self ht))
  let C := contactSet Ω φ p
  have cc : Convex ℝ C := convex_contactSet cv p
  have zC (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : z s ∈ C :=
    cc.segment_subset ⟨sub xu,px⟩ ⟨sub yu,py⟩ (lineMap_mem_segment ℝ x y hs)
  have atz := zC t (Ioo_subset_Icc_self ht)
  have germ : y-x ∈ flatDirectionsOn Ω φ (z t) := by
    rw [flatDirectionsOn_eq_lineGerms cv atz.1 atz.2]
    change ∀ᶠ s : ℝ in 𝓝 0, z t+s • (y-x) ∈ C
    have ct : Tendsto (fun s : ℝ => t+s) (𝓝 0) (𝓝 t) := by
      have cont : Continuous (fun s : ℝ => t+s) := by fun_prop
      simpa only [add_zero] using cont.tendsto 0
    filter_upwards [ct (Ioo_mem_nhds ht.1 ht.2)] with s hs
    have eq : z t+s • (y-x)=z (t+s) := by simp only [z,AffineMap.lineMap_apply_module',add_smul]; abel
    exact eq ▸ zC (t+s) (Ioo_subset_Icc_self hs)
  have eq := tangent (z t) zU level (y-x) germ
  rw [map_sub] at eq
  linarith

/-- The positive-side vessel fills its own side and avoids the negative
side locally, including when the cutting plane misses the chart origin. -/
theorem one_sided_vessel (W : MixedChartWindow 3) (i : Fin 4) (B : Fin 2 → W.Entry)
    (φ : W.Entry) {D U : Set (Space 3)} (od : IsOpen D) (inside : D ⊆ interior W.region)
    (zero : W.mass i (Fin.cons φ B) D=0) (ou : IsOpen U) (bu : Bornology.IsBounded U)
    (cu : Convex ℝ U) (sub : U ⊆ D) (L : Space 3 →L[ℝ] ℝ) (h : ℝ)
    (tangent : ∀ z ∈ U, L z = h → ∀ d ∈ flatDirectionsOn W.domain φ.val z, L d=0) :
    let P := U ∩ {z | h < L z}
    let E := contactVessel W.domain P φ.val
    MeasurableSet E ∧ ColumnDivergenceFree D (cutTensor (fun v w => W.mixedHessianTensor i B v w) E) ∧
      P ⊆ E ∧ ∀ z ∈ U, L z < h → z ∉ E := by
  intro P E
  have dom : U ⊆ W.domain := sub.trans (inside.trans (interior_subset.trans W.subset))
  have s := open_core_vessel W i B φ od inside zero (ou.inter (isOpen_lt continuous_const L.continuous))
    (bu.subset (inter_subset_left (t:={z | h < L z}))) (inter_subset_left.trans dom)
  refine ⟨s.1,s.2,core_subset_contactVessel W.isOpen φ.property (inter_subset_left.trans dom),?_⟩
  rintro z zu zn ⟨_,p,pz,y,yp,py⟩
  exact no_crossing φ.property cu dom L h tangent zu yp.1 zn yp.2 pz py

end AFEquality.Extrusion.PlaneFlux
