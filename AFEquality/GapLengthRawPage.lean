/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawLines

/-! The Euclidean page built from the short-return property on its
axis and the plane variation on the far edge. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module RuledQuadric
open scoped Topology

theorem GapPageAxis.page {Ω F a R} {S : GapNullBall Ω F a R} {W : GapRulingWindow S} {j k K h}
    (P : GapPageAxis W j k K h) (N : Set (Space 3)) (G : Fin 3 → Space 3 → ℝ)
    (lines : GapLengthLines G (gapGraphExtremes K Ω F j) N (gapGraphPartner Ω (F j))
      (gapAxialSlope Ω (F k) 1) (gapAxialSlope Ω (F k) 2) h)
    (closed : IsClosed K) (convex : Convex ℝ K) (scale : h≤W.edgeRadius/5)
    (den : ∀ x ∈ gapGraphExtremes K Ω F j ∩ N, (gapUnit (gapFlatSpace Ω (F k) x)).val 0 ≠ 0)
    {ℓ : ℝ} (length : ℓ≤W.edgeRadius/8)
    (buffer : ∀ s ∈ gapAxisTrace (gapGraphExtremes K Ω F j) h, closedBall (gapAxis s) ℓ ⊆ interior K)
    (returns : ∀ s ∈ gapAxisTrace (gapGraphExtremes K Ω F j) h, ∀ v : Sphere 3,
      v.val ∈ gapFlatSpace Ω (F j) (gapAxis s) → ∃ t ∈ Ioo 0 ℓ, extremeOn Ω F (gapAxis s+t • v.val))
    (twist : ∀ q ∈ gapGraphExtremes K Ω F j, q ∈ interior K → ∀ δ>0, ∃ w ∈ ball q δ,
      w ∈ gapRuling Ω (F k) q ∧ extremeOn Ω F w ∧ gapTangentPlane Ω F j k w ≠ gapTangentPlane Ω F j k q) :
    GapLengthPage G (gapGraphExtremes K Ω F j) N (gapGraphPartner Ω (F j))
      (gapAxialSlope Ω (F k) 1) (gapAxialSlope Ω (F k) 2) h := by
  let E := gapGraphExtremes K Ω F j
  let B := gapGraphPartner Ω (F j)
  let A (x : Space 3) := (gapRuling Ω (F k) x : Set (Space 3))
  let planes := gapTangentPlane Ω F j k
  have graphs (x) (hx : x ∈ E) : range (B x).point=(gapRuling Ω (F j) x : Set (Space 3)) :=
    S.graph_range (W.inside (P.within hx.1)) hx.2.1 hx.2.2
  have complete (z : ℝ) (hz : z ∈ gapAxisTrace E h ∩ gapPageStarts E B) :
      ∃ q ∈ E, q ∈ interior K ∧ 0<q 1 ∧ |q 0-z|≤W.edgeRadius/8 ∧
        TwoSidedGapIncidence E N B A planes (gapAxialSlope Ω (F k) 1) (gapAxialSlope Ω (F k) 2) z W.edgeRadius q := by
    let p := gapAxis z
    let u := gapUnit (gapFlatSpace Ω (F j) p)
    have ep : p ∈ E := hz.1.2
    have rk := (S.flat_chord (W.inside (P.within ep.1)) ep.2.1 j).1
    obtain ⟨v,pv,vm,repr⟩ : ∃ v : Sphere 3, 0<v.val 1 ∧ v.val ∈ gapFlatSpace Ω (F j) p ∧
        gapPartnerOfDirection p v.val=B p := by
      rcases lt_or_gt_of_ne ep.2.2 with lt|gt
      · let v : Sphere 3 := ⟨-u.val,mem_sphere_zero_iff_norm.mpr (by rw [norm_neg,mem_sphere_zero_iff_norm.mp u.property])⟩
        refine ⟨v,by simpa [v,u] using lt,(gapFlatSpace Ω (F j) p).neg_mem (gapUnit_mem rk),?_⟩
        change gapPartnerOfDirection p (-u.val) = gapPartnerOfDirection p u.val
        simpa using gapPartnerOfDirection_smul p u.val (c := -1) (by norm_num)
      · exact ⟨u,gt,gapUnit_mem rk,rfl⟩
    obtain ⟨t,ht,ex⟩ := returns z hz.1 v vm
    have dist (s : ℝ) : dist (p+s • v.val) p=|s| := by
      simp [dist_eq_norm,norm_smul,mem_sphere_zero_iff_norm.mp v.property]
    have tu : p+t • v.val ∈ interior K := buffer z hz.1 (mem_closedBall.mpr (by rw [dist,abs_of_pos ht.1]; exact ht.2.le))
    have anchor : p ∈ interior K := buffer z hz.1 (mem_closedBall_self (ht.1.trans ht.2).le)
    have inE := W.graph_patch_on_line P.within ep (show p+t • v.val ∈ gapRuling Ω (F j) p from
      AffineSubspace.mem_mk'.mpr (by simpa using (gapFlatSpace Ω (F j) p).smul_mem t vm)) (interior_subset tu) ex
    let X := t*v.val 1
    have xp : 0<X := mul_pos ht.1 pv
    have norm1 := PiLp.norm_apply_le v.val (1 : Fin 3)
    have coef : v.val 1 ≤ 1 := (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp v.property] using norm1)
    have xsmall : X<ℓ := (mul_le_of_le_one_right ht.1.le coef).trans_lt ht.2
    have endpoint : (B p).point X=p+t • v.val := by
      rw [← repr,gapPartnerOfDirection_point _ _ pv.ne']
      simp [p,gapAxis,X,mul_div_cancel_right₀ _ pv.ne']
    obtain ⟨y,hy,ey,gap⟩ := gap_partner_far_end hz.2 (W.closed_graph_trace P.within closed ep ℓ)
      ⟨X,⟨xp,xsmall⟩,endpoint.symm ▸ inE⟩
    have before : y≤X := le_of_not_gt (fun e => gap X ⟨xp,e⟩ (endpoint.symm ▸ inE))
    let q := (B p).point y
    have py : q=p+(y/v.val 1) • v.val := by
      dsimp only [q]; rw [← repr,gapPartnerOfDirection_point _ _ pv.ne']; simp [p,gapAxis]
    have under : y/v.val 1≤t := (div_le_iff₀ pv).mpr before
    have qi : q ∈ interior K := buffer z hz.1 (mem_closedBall.mpr (by
      rw [py,dist,abs_of_pos (div_pos hy.1 pv)]; exact under.trans ht.2.le))
    have bound := PiLp.norm_apply_le (q-p) (0 : Fin 3)
    have limit : |q 0-z|≤W.edgeRadius/8 := by
      have step : ‖q-p‖=y/v.val 1 := by rw [py,add_sub_cancel_left,norm_smul,
        mem_sphere_zero_iff_norm.mp v.property,mul_one,Real.norm_eq_abs,abs_of_pos (div_pos hy.1 pv)]
      simpa only [PiLp.sub_apply,p,gapAxis,xyz_first,Real.norm_eq_abs] using
        bound.trans (step.le.trans (under.trans (ht.2.le.trans length)))
    exact ⟨q,ey,qi,by simpa [q,GapPartnerLine.point] using hy.1,limit,W.page_return_incidence P.kinds P.within
      convex N den z ep (P.axis_line z ep.1) y hy.1 ey gap⟩
  refine {toGapLengthLines := lines,strip := ?_,tip_twist := ?_}
  · intro z hz
    obtain ⟨q,qe,_,pos,shift,inc⟩ := complete z hz
    have left : (z-W.edgeRadius,0) ∈ gapStripHull A z W.edgeRadius q :=
      subset_convexHull ℝ _ (Or.inl ⟨⟨le_rfl,by linarith [W.edgeRadius_pos]⟩,rfl⟩)
    have right : (z+W.edgeRadius,0) ∈ gapStripHull A z W.edgeRadius q :=
      subset_convexHull ℝ _ (Or.inl ⟨⟨by linarith [W.edgeRadius_pos],le_rfl⟩,rfl⟩)
    have tip : (q 0,q 1) ∈ gapStripHull A z W.edgeRadius q := subset_convexHull ℝ _
      (Or.inr ⟨q,⟨AffineSubspace.self_mem_mk' _ _,mem_closedBall_self W.edgeRadius_pos.le⟩,rfl⟩)
    exact gap_page_incidence_of_convex_strip hz.1.1 scale W.edgeRadius_pos pos shift (convex_convexHull ℝ _)
      left right tip inc.same_kind inc.other_kind
  · intro z hz
    obtain ⟨q,qe,qi,pos,shift,inc⟩ := complete z hz
    have cont (i) := (S.slope_continuity (W.inside (P.within qe.1)) qe.2.1 j
      (LinearIsometryEquiv.refl ℝ (Space 3)) i 1 qe.2.2).mono (show E ⊆ {w | extremeOn Ω F w} from fun _ h => h.2.1)
    refine ⟨q,qe,pos,inc.partner_line,cont 0,cont 2,?_⟩
    apply far_edge_twist_of_plane_variation B A planes inc.common_plane
    · intro w hw
      rw [graphs w hw,Set.union_comm]
      exact gapTangentPlane_span Ω F j k w
    · intro w hw
      have diff : gapFlatSpace Ω (F j) w ≠ gapFlatSpace Ω (F k) w :=
        P.kinds.elim (fun e => by simpa only [e.1,e.2] using (W.labels w (P.within hw.1) hw.2.1).2)
        (fun e => by simpa only [e.1,e.2] using (W.labels w (P.within hw.1) hw.2.1).2.symm)
      have r₁ := (S.flat_chord (W.inside (P.within hw.1)) hw.2.1 j).1
      have r₂ := (S.flat_chord (W.inside (P.within hw.1)) hw.2.1 k).1
      have b := Submodule.finrank_sup_add_finrank_inf_eq (gapFlatSpace Ω (F j) w) (gapFlatSpace Ω (F k) w)
      rw [r₁,r₂] at b
      rw [show planes w=gapTangentPlane Ω F j k w from rfl,gapTangentPlane,AffineSubspace.direction_mk']
      exact (two_lines_fill_plane r₁ r₂ diff (V := gapFlatSpace Ω (F j) w ⊔ gapFlatSpace Ω (F k) w)
        (by omega) le_sup_left le_sup_right).2
    · exact fun w hw => ⟨AffineSubspace.self_mem_mk' _ _,(lines.through_point w hw).2⟩
    · exact qe
    · intro p hp
      exact congrArg (fun L : AffineSubspace ℝ (Space 3) => (L : Set (Space 3)))
        (S.ruling_at (W.inside (P.within qe.1)) qe.2.1 k hp.2 (W.within_chord (P.within qe.1) (P.within hp.1.1)))
    · apply Metric.mem_closure_iff.mpr
      intro δ dp
      have iq : ∀ᶠ x in 𝓝 q, x ∈ interior K := isOpen_interior.mem_nhds qi
      obtain ⟨s,sp,near⟩ := Metric.mem_nhds_iff.mp (iq.and
        (S.graphable_near (W.inside (P.within qe.1)) qe.2.1 j 1 qe.2.2))
      obtain ⟨w,hw,line,ex,dif⟩ := twist q qe qi (min s δ) (lt_min sp dp)
      have hit := near (ball_subset_ball (min_le_left ..) hw)
      exact ⟨w,⟨⟨⟨interior_subset hit.1,ex,hit.2 ex⟩,line⟩,dif⟩,
        (dist_comm w q) ▸ (mem_ball.mp hw).trans_le (min_le_right s δ)⟩

end AFEquality.Parabolic
