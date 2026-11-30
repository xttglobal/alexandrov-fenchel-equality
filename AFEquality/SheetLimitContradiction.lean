/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SeparatedTracePositivity
import AFEquality.SheetCylindricalField
import AFEquality.SheetVesselFluxLimit
import AFEquality.ParallelSlotMass
import AFEquality.CompactSlopeVessel
import AFEquality.SheetContactVessel

/-! Incompatibility of a bent cylindrical limit with compact-slope
flux in the approaching windows. Contact cuts are constructed from the test. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set Filter MeasureTheory Metric Parabolic
open scoped Topology NNReal ENNReal RealInnerProductSpace
variable (W : MixedChartWindow 3) (i : Fin 4)

/-- The contradiction on the normalized cylinder. One transverse diagonal
suffices, and its slope cuts are the saturations of compact subsets of the
open slab. -/
theorem no_bent_limit_of_sheet_flux
    (U : ℝ → ℝ) (cu : ConvexOn ℝ W.domain (fun x => U (x 0))) (G : W.Entry)
    (B : ℕ → Fin 2 → W.Entry) (φ : ℕ → W.Entry)
    (lim : ∀ j, TendstoLocallyUniformlyOn (fun n => (B n j).val) ((![⟨_,cu⟩,G] : Fin 2 → W.Entry) j).val atTop W.domain)
    {D O : Set (Space 3)} (op : IsOpen D) (di : D⊆interior W.region) (oo : IsOpen O) (od : O⊆D)
    {L b h R : ℝ} (lp : 0<L) (bp : 0<b) (rp : 0<R)
    (slab : ∀ x∈O, |x 0|≤L/2) (seg : ∀ t∈Icc (-b) b, xyz 0 t h∈O)
    (axial : ∀ d∈Ioo 0 R, 2*U 0<U (-d)+U d)
    (bend : 2*G.val (xyz 0 0 h)<G.val (xyz 0 (-b) h)+G.val (xyz 0 b h))
    (width : ∀ C, IsCompact C → C⊆O → ∃ K : Set (Space 3), IsCompact K ∧ K⊆D ∧
      ∀ n x, x∈contactVessel W.domain C (φ n).val → x∈D → |x 0|<L → x∈K)
    (flux : ∀ n (Q : Set (Space 3 →L[ℝ] ℝ)), IsCompact Q →
      ColumnDivergenceFree D (cutTensor (fun u v => W.mixedHessianTensor i (B n) u v)
        (slopeHit W.domain (φ n).val Q))) : False := by
  let base : Fin 2 → W.Entry := ![⟨_,cu⟩,G]
  let q := W.rankOneQuadratic (coordinateAxis 2)
  let μ := W.mass i (Fin.cons q base)
  have evalQ (j : Fin 3) (x : Space 3) : (W.rankOneQuadratic (coordinateAxis j)).val x=(x j)^2/2 := by
    simp [rankOneQuadratic,coordinateAxis,EuclideanSpace.inner_single_right]
  have cv : ConvexOn ℝ W.domain (fun x => (x 2)^2/2) := (W.rankOneQuadratic (coordinateAxis 2)).property.congr (fun x _ => evalQ 2 x)
  have perm : (Fin.cons q base : Fin 3 → W.Entry) = (![⟨_,cu⟩,⟨_,cv⟩,G] : Fin 3 → W.Entry) ∘ Equiv.swap 0 1 := by
    have eq : q=(⟨_,cv⟩ : W.Entry) := Subtype.ext (funext (evalQ 2))
    funext j
    fin_cases j <;> simp [base,eq,Equiv.swap_apply_of_ne_of_ne]
  have pos : 0<μ.real O := by
    dsimp only [μ]
    rw [perm,W.mass_reindex]
    exact W.mass_pos_of_transverse_bend i U (fun z => z^2/2) G cu cv oo (od.trans di) bp rp
      (s:=0) (y:=0) (z:=h) (by simpa using seg) (by simpa using axial)
      (fun d hd => by nlinarith only [sq_pos_of_pos hd.1]) (by simpa using bend)
  obtain ⟨C,sub,ck,hC⟩ := oo.measurableSet.exists_lt_isCompact_of_ne_top (measure_ne_top μ O)
    (show 0<μ O from pos_iff_ne_zero.mpr (fun e => by simp [Measure.real,e] at pos))
  obtain ⟨g,cg,kg,sg,one,rangeG⟩ := smooth_window_cutoff ck oo sub
  have positive : 0<∫ x,g x ∂μ := by
    have realC : 0<μ.real C := ENNReal.toReal_pos hC.ne' (measure_ne_top _ _)
    exact realC.trans_le (measureReal_le_cutoff_integral μ ck.measurableSet
      (cg.continuous.integrable_of_hasCompactSupport kg) (fun x => (rangeG x).1) (fun x hx => (one.self_of_nhdsSet x hx).ge))
  let E (n : ℕ) := contactVessel W.domain (tsupport g) (φ n).val
  have src := (sg.trans od).trans (di.trans (interior_subset.trans W.subset))
  have compactSlope (n) := compact_core_slopes W.isOpen (φ n).property kg src
  have covers (n) : tsupport g⊆E n := core_subset_contactVessel W.isOpen (φ n).property src
  obtain ⟨K,kK,subK,wide⟩ := width (tsupport g) kg sg
  let χ : ContDiffBump (0 : ℝ) := ⟨L/2,L,half_pos lp,half_lt_self lp⟩
  have plate (x) (hx : x∈tsupport g) : χ (x 0)=1 := χ.one_of_mem_closedBall (by
    rw [mem_closedBall,Real.dist_eq,sub_zero]; exact slab _ (sg hx))
  obtain ⟨V,smooth,compact,sV,mid,low⟩ := exists_cylindrical_field op kK subK χ χ.contDiff χ.nonneg' E
    (fun n x hx xd ne => wide n x hx xd (by
      have m : x 0 ∈ Function.support χ := ne
      rwa [χ.support_eq,mem_ball,Real.dist_eq,sub_zero] at m)) (sg.trans od) (fun x => (rangeG x).2) plate
  have ax : W.mass i (Fin.cons (W.rankOneQuadratic (coordinateAxis 0)) base)=0 := by
    apply W.mass_zero_of_parallel_slots i 0 (W.rankOneQuadratic (coordinateAxis 0)) ⟨_,cu⟩ G
    · intro x _ y _ e
      rw [evalQ,evalQ,e]
    · exact fun _ _ _ _ e => congrArg U e
  exact positive.ne' (W.limit_diagonal_test_of_cut_flux i B base lim ax di E
    (fun n => measurable_slopeHit W.isOpen (φ n).property (compactSlope n))
    (fun n => flux n _ (compactSlope n)) cg.continuous (sg.trans od) (fun x => (rangeG x).1)
    covers smooth compact sV mid low)

end AFEquality.Extrusion.MixedChartWindow
