/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapIntrinsicSquare
import AFEquality.GapDoubleRibbonPlane
import AFEquality.RuledStripPlane
import AFEquality.RulingPlaneVariation

/-! The odd ruling lines over an open parameter interval cannot all lie
in one affine plane. Transversality in the grid gives distinct entry lines
at the stem, where the tangent plane varies along the base ruling. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter Module RuledQuadric
open scoped Topology

private theorem rank_one_unit {H : Submodule ℝ (Space 3)} (rank : finrank ℝ H=1)
    (u : Sphere 3) (mem : u.val∈H) : ℝ ∙ u.val=H := by
  have nz : u.val≠0 := fun h => by simpa [h] using mem_sphere_zero_iff_norm.mp u.property
  exact Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr mem)
    (by rw [rank,finrank_span_singleton nz])

theorem ExtremeRulingGrid.nonplanar_odd_lines {Ω G r δ R y} (P : ExtremeRulingGrid Ω G r δ y)
    (S : GapNullBall Ω G 0 R) (room : 3*r≤R) (width : 0<δ) :
    ∀ {a b : ℝ}, a<b → Ioo a b ⊆ Ioo (-δ) δ →
      ∀ A : AffineSubspace ℝ (Space 3), finrank ℝ A.direction=2 →
        ¬∀ s∈Ioo a b, affineLine (y+s • P.base.val) (P.odd s).val ⊆ A := by
  let stem (s : ℝ) := y+s • P.base.val
  have zero : (0:ℝ) ∈ Icc (-δ) δ := ⟨by linarith,width.le⟩
  have atStem {s : ℝ} (hs : s∈Icc (-δ) δ) : stem s∈{x | extremeOn Ω G x} ∩ ball 0 r := by
    simpa [stem] using P.extreme s hs 0 zero
  have base : y∈{x | extremeOn Ω G x} ∩ ball 0 r := by simpa [stem] using atStem zero
  have rr : r≤R := by linarith [mem_ball.mp base.2,dist_nonneg (x:=y) (y:=0)]
  obtain ⟨rank,_,along⟩ := S.flat_chord ((ball_subset_ball rr) base.2) base.1 1
  have first := rank_one_unit rank P.base P.base_mem
  intro a b ab inc A dim flat
  let s := (a+b)/2
  have si : s∈Ioo a b := ⟨by dsimp [s]; linarith,by dsimp [s]; linarith⟩
  have zs := atStem (Ioo_subset_Icc_self (inc si))
  let z := stem s
  have xR := (ball_subset_ball rr) zs.2
  have line : z∈gapRuling Ω (G 1) y := AffineSubspace.mem_mk'.mpr (by
    change y+s • P.base.val-y∈_; rw [add_sub_cancel_left]; exact (gapFlatSpace Ω (G 1) y).smul_mem s P.base_mem)
  have clos : dist z y<R-dist y 0 := by
    have d := dist_triangle z 0 y
    rw [dist_comm 0 y] at d
    linarith [mem_ball.mp zs.2,mem_ball.mp base.2]
  have localFlat : gapFlatSpace Ω (G 1) z=ℝ ∙ P.base.val := (along z line clos).1.trans first.symm
  let ρ := min (s-a) (b-s)
  have pos : 0<ρ := lt_min (sub_pos.mpr si.1) (sub_pos.mpr si.2)
  have hs := Ioo_subset_Icc_self (inc si)
  have span := rank_one_unit (S.flat_chord xR zs.1 0).1 (P.odd s) (P.odd_mem s hs)
  have u : (P.double s 0).val∈gapFlatSpace Ω (G 1) z := by
    simpa [z,stem] using P.double_mem s hs 0 zero
  have diff : gapFlatSpace Ω (G 1) z≠gapFlatSpace Ω (G 0) z := by
    intro same
    apply P.transverse s hs 0 zero
    rwa [span,← same]
  apply S.no_plane_of_varying_ruling xR zs.1 (Equiv.refl _) diff
    (S.ruling_varying_plane xR zs.1 1 0 diff) A dim pos
  intro q near rule
  have inSpan : q-z ∈ ℝ ∙ P.base.val := localFlat ▸ AffineSubspace.mem_mk'.mp rule
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp inSpan
  have dist : |k|<ρ := by
    have bound := mem_ball.mp near
    rw [dist_eq_norm,← hk,norm_smul,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp P.base.property,
      mul_one] at bound
    exact bound
  have sk : s+k∈Ioo a b := by
    obtain ⟨neg,plus⟩ := abs_lt.mp dist
    exact ⟨by linarith [min_le_left (s-a) (b-s)],by linarith [min_le_right (s-a) (b-s)]⟩
  have atq : q=stem (s+k) := by
    change k • P.base.val=q-(y+s • P.base.val) at hk
    dsimp only [stem]; rw [add_smul]; rw [hk]; abel
  rw [atq]
  have ez := atStem (Ioo_subset_Icc_self (inc sk))
  have odd := rank_one_unit (S.flat_chord ((ball_subset_ball rr) ez.2) ez.1 0).1
    (P.odd (s+k)) (P.odd_mem (s+k) (Ioo_subset_Icc_self (inc sk)))
  intro v hv
  have od : v-stem (s+k) ∈ ℝ ∙ (P.odd (s+k)).val := odd ▸ AffineSubspace.mem_mk'.mp hv
  obtain ⟨t,eq⟩ := Submodule.mem_span_singleton.mp od
  exact flat (s+k) sk ⟨t,by change v=stem (s+k)+t • (P.odd (s+k)).val; rw [eq]; abel⟩

end AFEquality.Parabolic
