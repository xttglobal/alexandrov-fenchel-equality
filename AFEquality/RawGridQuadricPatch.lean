/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledStripOpenPatch
import AFEquality.RuledStripPhysicalTwist
import AFEquality.RuledStripSegmentDensity
import AFEquality.NormalFormGridSections
import AFEquality.RawNoGapPatchTransport

/-! The unnormalized extreme quadric patch from a fixed-pair incidence square.
The open patch, its odd lines, and the limiting double lines all refer to
the same split form in the original coordinates. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter Module RuledQuadric
open scoped Topology

/-- At a point on an odd stroke, the intrinsic odd flat is precisely the
span of the unit at its stem, including the endpoints of the stroke. -/
theorem ExtremeRulingGrid.odd_span_on_grid {Ω G r δ R y} (P : ExtremeRulingGrid Ω G r δ y)
    (S : GapNullBall Ω G 0 R) (room : 3*r≤R) (dp : 0<δ)
    {s t : ℝ} (hs : s∈Icc (-δ) δ) (ht : t∈Icc (-δ) δ) :
    gapFlatSpace Ω (G 0) (P.point s t)=ℝ ∙ (P.odd s).val := by
  let x := y+s • P.base.val
  have zero : (0 : ℝ)∈Icc (-δ) δ := ⟨neg_nonpos.mpr dp.le,dp.le⟩
  have stem : x∈{z | extremeOn Ω G z} ∩ ball 0 r := by simpa [x] using P.extreme s hs 0 zero
  have endpt := (P.extreme s hs t ht).2
  have rr : r≤R := by linarith [S.positive]
  obtain ⟨rank,_,along⟩ := S.flat_chord ((ball_subset_ball rr) stem.2) stem.1 0
  have dir := P.odd_mem s hs
  have line : P.point s t ∈ gapRuling Ω (G 0) x := by
    apply AffineSubspace.mem_mk'.mpr
    change x+t • (P.odd s).val-x ∈ gapFlatSpace Ω (G 0) x
    rw [add_sub_cancel_left]
    exact (gapFlatSpace Ω (G 0) x).smul_mem t dir
  have hit : dist (P.point s t) x<R-dist x 0 := by
    have d := dist_triangle (P.point s t) 0 x
    rw [dist_comm 0 x] at d
    change P.point s t∈ball 0 r at endpt
    linarith [mem_ball.mp stem.2,mem_ball.mp endpt]
  have nz : (P.odd s).val≠0 := fun eq => by simpa [eq] using mem_sphere_zero_iff_norm.mp (P.odd s).property
  rw [(along _ line hit).1]
  exact (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr dir)
    (by rw [rank,finrank_span_singleton nz])).symm

/-- The rectangle outputs and the twist condition produce an
ambient-open extreme quadric patch. Its ambient open set lies in the
inner ball, so either that ball or the larger null ball can be the target. -/
theorem ExtremeRulingGrid.extremeQuadricPatch_of_rectangles {Ω G r δ R y}
    (P : ExtremeRulingGrid Ω G r δ y) (S : GapNullBall Ω G 0 R) (room : 3*r≤R) (dp : 0<δ)
    {D : Set (Space 3)} (target : ball 0 r⊆D)
    (pair : ∀ z∈ball (0 : Space 3) r, extremeOn Ω G z → fixedDoublePair Ω G z) :
    let stem := fun s : ℝ => y+s • P.base.val
    let dir := fun s : ℝ => (P.odd s).val
    let B := fun q : ℝ × ℝ => P.point q.1 q.2
    (∀ {a b c d : ℝ}, a<b → c<d → Ioo a b⊆Ioo (-δ) δ → Ioo c d⊆Ioo (-δ) δ →
      Nonempty (TransverseGraph stem dir (Ioo a b) (Ioo c d)) ∧
        transverseSegmentIn Ω G (B '' (Ioo a b ×ˢ Ioo c d))) →
    (∀ {a b : ℝ}, a<b → Ioo a b⊆Ioo (-δ) δ → ∀ A : AffineSubspace ℝ (Space 3),
      finrank ℝ A.direction=2 → ¬∀ s∈Ioo a b, affineLine (stem s) (dir s)⊆A) →
    ∃ T O p, ExtremeQuadricPatch Ω D G T O p := by
  intro stem dir B sections twist
  have unit (u : Sphere 3) := mem_sphere_zero_iff_norm.mp u.property
  obtain ⟨l,h,s₀,_,sub,mid,T,O,op,mark,roots,cover⟩ := open_quadric_from_rectangle_sections y P.base.val
    (unit _) dir dp (fun s _ => unit (P.odd s)) (fun ab cd left right => (sections ab cd left right).1)
    (fun ab inc => nonplanar_fibres_of_affine (Set.nonempty_Ioo.mpr ab) stem dir (twist ab inc))
  let K := Ioo l h ×ˢ Ioo (-δ) δ
  let W := B '' K
  have first : Ioo l h ⊆ Icc (-δ) δ := sub.trans Ioo_subset_Icc_self
  have cd : ContinuousOn dir (Ioo l h) := continuous_subtype_val.comp_continuousOn (P.odd_continuous.mono first)
  have cb : ContinuousOn B K :=
    (continuous_const.continuousOn.add (continuous_fst.continuousOn.smul continuous_const.continuousOn)).add
      (continuous_snd.continuousOn.smul (cd.comp continuous_fst.continuousOn (fun _ q => q.1)))
  have loc {z : Space 3} (hz : z∈W) : z∈{x | extremeOn Ω G x} ∩ ball 0 r := by
    obtain ⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩ := hz
    exact P.extreme s (first hs) t (Ioo_subset_Icc_self ht)
  have root {z : Space 3} (hz : z∈W) : splitForm (T (z,1))=0 := by
    obtain ⟨⟨s,t⟩,⟨hs,_⟩,rfl⟩ := hz
    exact roots s hs t
  have dense := dense_double_segments_of_rectangles cb (fun _ hz => (loc hz).1)
    (fun ab cd left right => (sections ab cd (left.trans sub) right).2)
  have rr : r≤R := by linarith [S.positive]
  have double {z : Space 3} (hz : z∈W) (d : Space 3) (mem : d∈gapFlatSpace Ω (G 1) z) :
      ∀ u : ℝ, splitForm (T (z+u • d,1))=0 := by
    obtain ⟨v,span,whole⟩ := quadric_flat_of_dense_germs S ((ball_subset_ball rr) (loc hz).2) (loc hz).1 T 1
      (by
        apply closure_mono _ (dense z hz)
        rintro w ⟨ex,v,flat,germ⟩
        exact ⟨ex,v,flat,germ.mono (fun _ hit => root hit)⟩)
    obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (span ▸ mem)
    intro u
    rw [← eq,smul_smul]
    exact whole (u*a)
  have zero : (0 : ℝ)∈Ioo (-δ) δ := ⟨neg_lt_zero.mpr dp,dp⟩
  have stemW : stem s₀∈W := ⟨(s₀,0),⟨mid,zero⟩,by simp [B,ExtremeRulingGrid.point,stem]⟩
  refine ⟨T,O∩ball 0 r,stem s₀,⟨op.inter isOpen_ball,inter_subset_right.trans target,
    ⟨mark,(loc stemW).2⟩,root stemW,fun z hz q => (loc (cover z hz.1 q)).1,?_⟩⟩
  intro z hz q j d flat
  have zw : z∈W := cover z hz.1 q
  have mem : d∈gapFlatSpace Ω (G j) z := Submodule.subset_span flat
  apply Eventually.of_forall
  fin_cases j
  · obtain ⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩ := zw
    have sp := P.odd_span_on_grid S room dp (first hs) (Ioo_subset_Icc_self ht)
    obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (sp ▸ mem)
    intro u
    change splitForm (T ((stem s+t • dir s)+u • d,1))=0
    rw [← eq,smul_smul]
    change splitForm (T (stem s+t • dir s+(u*a) • dir s,1))=0
    rw [show stem s+t • dir s+(u*a) • dir s=stem s+(t+u*a) • dir s by module]
    exact roots s hs (t+u*a)
  · exact double zw d mem
  · have same : gapFlatSpace Ω (G 1) z=gapFlatSpace Ω (G 2) z := (pair z (loc zw).2 (loc zw).1).1
    exact double zw d (same.symm ▸ mem)

/-- In a centered saturated null ball the only further input is empty
interior of its extreme set on the inner ball. The quadric patch is for
the original triple and is contained in that same inner ball. -/
theorem GapNullBall.raw_quadric_patch_of_empty_interior {Ω G R r} (S : GapNullBall Ω G 0 R)
    (rp : 0<r) (room : 3*r≤R) (base : extremeOn Ω G 0)
    (pair : ∀ z∈ball (0 : Space 3) r, extremeOn Ω G z → fixedDoublePair Ω G z)
    (nogap : ∀ z∈ball (0 : Space 3) r, extremeOn Ω G z → ∀ j v,
      v∈ball (0 : Space 3) r → v∈gapRuling Ω (G j) z → extremeOn Ω G v)
    (empty : interior ({z | extremeOn Ω G z} ∩ ball (0 : Space 3) r)=∅) :
    ∃ T O p, ExtremeQuadricPatch Ω (ball 0 r) G T O p := by
  obtain ⟨δ,dp,_,⟨P⟩⟩ := S.raw_center_grid base rp room (fun z hz ex => (pair z hz ex).2) nogap
  apply P.extremeQuadricPatch_of_rectangles S room dp Subset.rfl pair
  · intro a b c d ab cd left right
    have inc := ball_subset_ball (x := (0 : Space 3)) (show r≤R by linarith)
    exact P.rectangle_section S room dp.le isOpen_ball inc empty (fun z hz ex => nogap z hz ex 1)
      ab cd (left.trans Ioo_subset_Icc_self) (right.trans Ioo_subset_Icc_self)
      (fun s hs t ht => (P.extreme _ (Ioo_subset_Icc_self (left hs)) _ (Ioo_subset_Icc_self (right ht))).2)
  · exact P.nonplanar_odd_lines S room dp

/-- The unnormalized quadric patch in the form used by the translation
and reindexing theorem. -/
theorem rawCenteredQuadricExistence_of_empty_interior
    (empty : ∀ {Ω : Set (Space 3)} {G : Fin 3 → Space 3 → ℝ} {R : ℝ}, GapNullBall Ω G 0 R →
      interior ({z | extremeOn Ω G z} ∩ ball (0 : Space 3) R)=∅) :
    RawCenteredQuadricExistence := by
  intro Ω G R r S rp room base pair nogap
  apply S.raw_quadric_patch_of_empty_interior rp room base pair nogap
  apply eq_empty_of_subset_empty
  exact (interior_mono (inter_subset_inter Subset.rfl (ball_subset_ball (by linarith : r≤R)))).trans_eq (empty S)

end AFEquality.Parabolic
