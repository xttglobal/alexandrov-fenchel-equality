/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawStrip
import AFEquality.GapDoubleRibbonTransfer
import AFEquality.AlignedRulings
import Mathlib.Analysis.Real.Cardinality

/-! A continuous slope on a compact set of extreme parameters fills
the interval between its values if it agrees across the gaps. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module RuledQuadric
open scoped Topology

theorem gap_trace_interval {K : Set ℝ} (compact : IsCompact K) {f : ℝ → ℝ} (cont : ContinuousOn f K)
    (gaps : ∀ s∈K, ∀ t∈K, s<t → Disjoint (Ioo s t) K → f s=f t)
    {p q : ℝ} (pm : p∈K) (qm : q∈K) : Icc (f p) (f q)⊆f '' K := by
  intro v hv
  by_contra missed
  have absent (x) (hx : x∈K) : f x≠v := fun h => missed ⟨x,hx,h⟩
  let L := {x∈K | f x≤v}
  let H := {x∈K | v≤f x}
  have lc : IsCompact L := compact.of_isClosed_subset (compact.isClosed.isClosed_le cont continuousOn_const) inter_subset_left
  have hc : IsCompact H := compact.of_isClosed_subset (compact.isClosed.isClosed_le continuousOn_const cont) inter_subset_left
  have ne : (L ×ˢ H).Nonempty := ⟨(p,q),⟨pm,hv.1⟩,⟨qm,hv.2⟩⟩
  obtain ⟨⟨s,t⟩,mem,low⟩ := (lc.prod hc).exists_isMinOn ne (continuous_fst.dist continuous_snd).continuousOn
  have sk : s∈K := mem.1.1
  have tk : t∈K := mem.2.1
  have sep : f s<f t := (lt_of_le_of_ne mem.1.2 (absent s sk)).trans_le mem.2.2
  have minL {x : ℝ} (xk : x∈K) (fx : f x≤v) : dist s t≤dist x t := isMinOn_iff.mp low (x,t) ⟨⟨xk,fx⟩,mem.2⟩
  have minH {x : ℝ} (xk : x∈K) (fx : v≤f x) : dist s t≤dist s x := isMinOn_iff.mp low (s,x) ⟨mem.1,⟨xk,fx⟩⟩
  rcases lt_trichotomy s t with st|st|ts
  · apply sep.ne (gaps s sk t tk st _)
    apply Set.disjoint_left.mpr
    intro y hy yk
    rcases le_total (f y) v with a|b
    · have h := minL yk a
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr st.le),Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hy.2.le)] at h
      linarith [hy.1]
    · have h := minH yk b
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr st.le),Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hy.1.le)] at h
      linarith [hy.2]
  · exact sep.ne (congrArg f st)
  · apply sep.ne (gaps t tk s sk ts _).symm
    apply Set.disjoint_left.mpr
    intro y hy yk
    rcases le_total (f y) v with a|b
    · have h := minL yk a
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ts.le),Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hy.1.le)] at h 
      linarith [hy.2]
    · have h := minH yk b
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ts.le),Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hy.2.le)] at h
      linarith [hy.1]

/-- The mixed-null transverse-plane theorem and axial alignment show that
the partner planes turn along every odd ruling. -/
theorem GapNullBall.odd_ruling_varying_plane {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x∈ball a R) (ex : extremeOn Ω F x) (σ : Equiv.Perm (Fin 3))
    (first : gapFlatSpace Ω (F (σ 0)) x≠gapFlatSpace Ω (F (σ 1)) x)
    (other : gapFlatSpace Ω (F (σ 0)) x≠gapFlatSpace Ω (F (σ 2)) x) {δ : ℝ} (dp : 0<δ) :
    ∃ z∈ball x δ, z∈gapRuling Ω (F (σ 0)) x ∧ extremeOn Ω F z ∧
      gapTangentPlane Ω F (σ 0) (σ 1) z≠gapTangentPlane Ω F (σ 0) (σ 1) x := by
  let U j := gapFlatSpace Ω (F (σ j)) x
  let P := U 0 ⊔ U 1
  have cap := Submodule.finrank_sup_add_finrank_inf_eq (U 0) (U 1)
  have rk (j) : finrank ℝ (U j)=1 := (S.flat_chord hx ex _).1
  rw [rk,rk] at cap
  have two := (two_lines_fill_plane (rk 0) (rk 1) first (V:=P) (by dsimp [P]; omega) le_sup_left le_sup_right).2
  let r := min δ ((R-dist x a)/3)
  have rp : 0<r := lt_min dp (by have room : 0<R-dist x a := sub_pos.mpr (show dist x a<R from hx); positivity)
  have clear : 2*r≤R-dist x a := by dsimp [r]; linarith [min_le_right δ ((R-dist x a)/3),show dist x a<R from hx]
  by_contra absent
  apply other (S.aligned_rulings_force_coincidence hx ex σ P two le_sup_left first ⟨r,rp,
    S.alignment_on_chord hx ex (σ 0) (σ 1) first P le_sup_left rp clear ?_⟩)
  intro z near line ez
  have same : gapTangentPlane Ω F (σ 0) (σ 1) z=gapTangentPlane Ω F (σ 0) (σ 1) x := by
    by_contra ne
    exact absent ⟨z,ball_subset_ball (min_le_left ..) near,line,ez,ne⟩
  have eq := congrArg AffineSubspace.direction same
  simp only [gapTangentPlane,AffineSubspace.direction_mk'] at eq
  change gapFlatSpace Ω (F (σ 0)) z ⊔ gapFlatSpace Ω (F (σ 1)) z=P at eq
  exact eq ▸ le_sup_right

end AFEquality.Parabolic

