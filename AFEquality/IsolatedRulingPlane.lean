/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.OneEndedRibbonGeometry
import AFEquality.GapLengthRawStrip

/-! At an isolated extreme point of a base ruling, the two neighboring
affine intervals of a distinct partner fill a disk in the plane of the two lines.
This is the isolated-point case of the tangential-plane argument for odd rulings. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module RuledQuadric

private theorem norm_generator (T : Submodule ℝ (Space 3)) (rank : finrank ℝ T=1) {r : ℝ} (hr : 0<r) :
    ∃ d : Space 3, ‖d‖=r ∧ ℝ ∙ d=T := by
  letI : Nontrivial T := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨d,hn⟩ := exists_norm_eq T hr.le
  have nz : (d : Space 3)≠0 := by intro eq; exact hr.ne' (hn.symm.trans (by change ‖(d : Space 3)‖=0; rw [eq,norm_zero]))
  exact ⟨d,hn,Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr d.property)
    (by rw [rank,finrank_span_singleton nz])⟩

theorem GapNullBall.tangent_plane_of_isolated {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x ∈ ball a R) (ext : extremeOn Ω F x) (j k : Fin 3)
    (different : gapFlatSpace Ω (F j) x ≠ gapFlatSpace Ω (F k) x)
    (isolated : x ∉ closure (({y | extremeOn Ω F y} ∩ (gapRuling Ω (F j) x : Set (Space 3))) \ {x})) :
    let H := gapFlatSpace Ω (F j) x ⊔ gapFlatSpace Ω (F k) x
    finrank ℝ H=2 ∧ ∃ δ>0, ∀ y ∈ ball x δ, y-x ∈ H → gapFlatSpace Ω (F k) y ≤ H := by
  let T := gapFlatSpace Ω (F j) x
  let U := gapFlatSpace Ω (F k) x
  intro H
  have distinct : k≠j := by rintro rfl; exact different rfl
  have room : 0<R-dist x a := sub_pos.mpr hx
  obtain ⟨ε,ep,empty⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x isolated
  let s := min ε (R-dist x a)/4
  have sp : 0<s := by dsimp [s]; positivity
  have small : 2*s<ε := by dsimp [s]; linarith [min_le_left ε (R-dist x a)]
  have fits : 2*s<R-dist x a := by dsimp [s]; linarith [min_le_right ε (R-dist x a)]
  obtain ⟨rj,_,along⟩ := S.flat_chord hx ext j
  have rk := (S.flat_chord hx ext k).1
  obtain ⟨v,vn,sv⟩ := norm_generator U rk sp
  have edge (u : Space 3) (hu : u ∈ U) (len : ‖u‖=s) :
      x+u ∈ gapRuling Ω (F k) x ∧ dist (x+u) x < R-dist x a := by
    refine ⟨AffineSubspace.mem_mk'.mpr (by simpa using hu),?_⟩
    rw [show dist (x+u) x=‖u‖ by simp [dist_eq_norm],len]
    linarith
  have vu : v ∈ U := sv ▸ Submodule.mem_span_singleton_self v
  have epos := edge v vu vn
  have eneg := edge (-v) (U.neg_mem vu) ((norm_neg v).trans vn)
  have side (d : Space 3) (dn : ‖d‖=s) (sd : ℝ ∙ d=T) :
      finrank ℝ H=2 ∧ ∀ s' t : ℝ, 0≤s' → |s'|<1/4 → |t|<1/4 →
        gapFlatSpace Ω (F k) (x+s' • d+t • v) ≤ H := by
    let m := x+d
    have dt : d ∈ T := sd ▸ Submodule.mem_span_singleton_self d
    have path (t : ℝ) : m+t • d=x+(1+t) • d := by dsimp [m]; module
    have line (t : ℝ) : m+t • d ∈ gapRuling Ω (F j) x :=
      AffineSubspace.mem_mk'.mpr (by change m+t • d-x ∈ T; rw [path,add_sub_cancel_left]; exact T.smul_mem _ dt)
    have size (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : dist (m+t • d) x ≤ 2*s := by
      rw [path,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by linarith [ht.1]),dn]
      exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) sp.le
    have bounds (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : dist (m+t • d) x<R-dist x a := (size t ht).trans_lt fits
    have domain (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : m+t • d ∈ Ω :=
      S.contains (ball_subset_closedBall (show m+t • d ∈ ball a R from
        (dist_triangle _ x a).trans_lt (by linarith [bounds t ht])))
    have gap (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) : ¬extremeOn Ω F (m+t • d) := by
      intro ex
      have ne : m+t • d ≠ x := by
        rw [path]; intro eq
        have bad : (1+t) • d =0 := add_left_cancel (eq.trans (add_zero x).symm)
        rcases smul_eq_zero.mp bad with b|b
        · linarith [ht.1]
        · simp [b] at dn; linarith
      exact empty (show m+t • d ∈ ball x ε from (size t ⟨ht.1.le,ht.2.le⟩).trans_lt small)
        (subset_closure ⟨⟨ex,line t⟩,ne⟩)
    obtain ⟨p,pl,pr,dm,left,_⟩ := gap_contact_across S.open_domain (S.convex k) m d domain
      (fun t ht => S.nonextreme_on_chord hx ext j (line t) (bounds t ⟨ht.1.le,ht.2.le⟩) (gap t ht) k dt)
    have atX : x ∈ contactSet Ω (F k) p := by simpa [m] using pl
    have atTip : x+2 • d ∈ contactSet Ω (F k) p := by convert pr using 1 <;> dsimp [m] <;> module
    have atMid : x+d ∈ contactSet Ω (F k) p := by
      have h := (convex_contactSet (S.convex k) p) atX atTip (by norm_num : 0≤(1/2:ℝ)) (by norm_num : 0≤(1/2:ℝ)) (by norm_num)
      convert h using 1 <;> module
    have e1 := S.ruling_contact hx ext k atX epos.1 epos.2
    have e2 : x-v ∈ contactSet Ω (F k) p := by simpa only [sub_eq_add_neg] using S.ruling_contact hx ext k atX eneg.1 eneg.2
    have at0 := along m (by simpa using line 0) (by simpa using bounds 0 (by constructor <;> norm_num))
    have tm : T≤gapFlatSpace Ω (F k) m := by rw [← sd]; exact (Submodule.span_singleton_le_iff_mem ..).mpr dm
    have fill := two_lines_fill_plane rj rk different (at0.2.2 k distinct)
      tm (by simpa [m] using left)
    have equal : H=gapFlatSpace Ω (F k) m := fill.1
    exact ⟨(congrArg (fun A : Submodule ℝ (Space 3) => finrank ℝ A) equal).trans fill.2,fun α β ha hb hc =>
      triangle_flat_directions (S.convex k) p x d v H ((le_sup_left : T≤H) dt) ((le_sup_right : U≤H) vu)
        e1 e2 atTip atMid fill.1.symm α β ha hb hc⟩
  obtain ⟨d,dn,sd⟩ := norm_generator T rj sp
  have pos := side d dn sd
  have neg := side (-d) ((norm_neg d).trans dn) (by rw [← neg_one_smul ℝ d,Submodule.span_singleton_smul_eq (by norm_num : IsUnit (-1:ℝ)) d,sd])
  obtain ⟨δ,dp,coords⟩ := small_plane_coordinates d v H (by change T ⊔ U=_; rw [sd,sv])
  refine ⟨pos.1,δ,dp,?_⟩
  intro y hy plane
  obtain ⟨t,u,ht,hu,eq⟩ := coords (y-x) plane (mem_ball_iff_norm.mp hy)
  have eval : x+t • d+u • v=y := by rw [add_assoc,eq,add_sub_cancel]
  rw [← eval]
  by_cases pn : 0≤t
  · exact pos.2 t u pn ht hu
  · simpa only [neg_smul,smul_neg,neg_neg] using neg.2 (-t) u (by linarith) (by simpa using ht) hu

end AFEquality.Parabolic
