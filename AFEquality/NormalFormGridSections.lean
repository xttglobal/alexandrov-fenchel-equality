/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NormalFormRectangleSections
import AFEquality.RawIncidenceSquare

/-! Transverse graph selection directly on the closed intrinsic grid, with
the rectangle, double ruling, and both stroke coordinates in their
original Euclidean normalization. -/

noncomputable section
namespace AFEquality.Parabolic.ExtremeRulingGrid
open Set Metric Filter Module RuledQuadric
open scoped Topology

/-- For the complete square, the intersection of an unbounded odd
ruling with the embedded square is exactly its own parameter fibre. -/
theorem point_on_fiber_iff {Ω G r δ R y} (P : ExtremeRulingGrid Ω G r δ y)
    (S : GapNullBall Ω G 0 R) (room : 3*r≤R) (width : 0≤δ) {s u v : ℝ}
    (hs : s∈Icc (-δ) δ) (hu : u∈Icc (-δ) δ) (hv : v∈Icc (-δ) δ) :
    P.point u v∈affineLine (y+s • P.base.val) (P.odd s).val ↔ u=s := by
  let A (t : ℝ) := y+t • P.base.val
  have zero : (0:ℝ)∈Icc (-δ) δ := ⟨neg_nonpos.mpr width,width⟩
  have atA {t} (ht : t∈Icc (-δ) δ) : A t∈{z | extremeOn Ω G z}∩ball 0 r := by
    simpa [A] using P.extreme _ ht 0 zero
  have yy : y∈{z | extremeOn Ω G z}∩ball 0 r := by simpa [A] using atA zero
  have rr : r≤R := by linarith [dist_nonneg (x:=y) (y:=0),mem_ball.mp yy.2]
  have close {a b : Space 3} (h : a∈ball 0 r) (k : b∈ball 0 r) : dist b a<R-dist a 0 := by
    have d := dist_triangle b 0 a
    rw [dist_comm 0 a] at d
    linarith [mem_ball.mp h,mem_ball.mp k]
  have stroke {f : Space 3 → ℝ} {x w : Space 3} (hw : w∈gapFlatSpace Ω f x) (t : ℝ) :
      x+t • w∈gapRuling Ω f x := AffineSubspace.mem_mk'.mpr (by simpa using (gapFlatSpace Ω f x).smul_mem t hw)
  constructor
  · rintro ⟨t,hit⟩
    by_contra distinct
    have onLine : P.point u v∈gapRuling Ω (G 0) (A s) := hit ▸ stroke (P.odd_mem s hs) t
    have pointNear := (P.extreme _ hu _ hv).2
    have same := S.same_kind_at_crossing ((ball_subset_ball rr) (atA hs).2) ((ball_subset_ball rr) (atA hu).2)
      (atA hs).1 (atA hu).1 0 onLine (stroke (P.odd_mem u hu) v) (close (atA hs).2 pointNear) (close (atA hu).2 pointNear)
    have other : A u∈gapRuling Ω (G 0) (A s) := same.symm ▸ AffineSubspace.self_mem_mk' _ _
    have diff : (u-s) • P.base.val∈gapFlatSpace Ω (G 0) (A s) := by
      have mem := AffineSubspace.mem_mk'.mp other
      change A u-A s∈_ at mem
      simpa only [A,add_sub_add_left_eq_sub,sub_smul] using mem
    have baseInOdd := ((gapFlatSpace Ω (G 0) (A s)).smul_mem_iff (sub_ne_zero.mpr distinct)).mp diff
    have baseEq := ((S.flat_chord ((ball_subset_ball rr) yy.2) yy.1 1).2.choose_spec (A s)
      (stroke P.base_mem s) (close yy.2 (atA hs).2)).1
    have baseInDouble : P.base.val∈gapFlatSpace Ω (G 1) (A s) := baseEq.symm ▸ P.base_mem
    have span {w : Sphere 3} {j} (mem : w.val∈gapFlatSpace Ω (G j) (A s)) :
        ℝ ∙ w.val=gapFlatSpace Ω (G j) (A s) :=
      Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr mem)
        (by rw [(S.flat_chord ((ball_subset_ball rr) (atA hs).2) (atA hs).1 j).1,
               finrank_span_singleton (show w.val≠0 by
                 intro e; simpa [e] using mem_sphere_zero_iff_norm.mp w.property)])
    have contrary : gapFlatSpace Ω (G 1) (A s)=ℝ ∙ (P.odd s).val :=
      (span baseInDouble).symm.trans ((span baseInOdd).trans (span (P.odd_mem s hs)).symm)
    have unit : (P.double s 0).val∈gapFlatSpace Ω (G 1) (A s) := by
      simpa [A] using P.double_mem s hs 0 zero
    exact P.transverse s hs 0 zero (contrary ▸ unit)
  · rintro rfl; exact ⟨v,rfl⟩

/-- Every open subrectangle of the given grid contains a graph of a double
line and a point at which a whole two-sided germ of the double line stays
in that same rectangle image. -/
theorem rectangle_section {Ω G r δ R y} (P : ExtremeRulingGrid Ω G r δ y) (S : GapNullBall Ω G 0 R)
    (room : 3*r≤R) (width : 0≤δ) {U : Set (Space 3)} (op : IsOpen U) (inside : U⊆ball 0 R)
    (empty : interior ({z | extremeOn Ω G z}∩U)=∅)
    (noGap : ∀ x∈U, extremeOn Ω G x → ∀ z∈U, z∈gapRuling Ω (G 1) x → extremeOn Ω G z)
    {a b c d : ℝ} (ab : a<b) (cd : c<d) (first : Ioo a b ⊆ Icc (-δ) δ)
    (second : Ioo c d ⊆ Icc (-δ) δ) (window : ∀ s∈Ioo a b, ∀ t∈Ioo c d, P.point s t∈U) :
    Nonempty (TransverseGraph (fun s => y+s • P.base.val) (fun s => (P.odd s).val) (Ioo a b) (Ioo c d)) ∧
    ∃ z∈(fun p : ℝ × ℝ => P.point p.1 p.2) '' (Ioo a b ×ˢ Ioo c d), ∃ v : Sphere 3,
      v.val∈gapFlatSpace Ω (G 1) z ∧ ∀ᶠ u : ℝ in 𝓝 0,
        z+u • v.val∈(fun p : ℝ × ℝ => P.point p.1 p.2) '' (Ioo a b ×ˢ Ioo c d) := by
  let K := Ioo a b ×ˢ Ioo c d
  apply transverse_section_in_open_rectangle S op inside empty 1 noGap _ _ ab cd
  · have cs : ContinuousOn (fun p : ℝ × ℝ => P.odd p.1) K :=
      P.odd_continuous.comp continuous_fst.continuousOn (fun _ h => first h.1)
    exact (continuous_const.add (continuous_fst.smul continuous_const)).continuousOn.add
      (continuous_snd.continuousOn.smul (continuous_subtype_val.continuousOn.comp cs (mapsTo_univ ..)))
  · intro x hx x' hx' eq
    obtain ⟨e,f⟩ := (P.point_eq_iff S room width (first hx.1) (second hx.2) (first hx'.1) (second hx'.2)).mp eq
    exact Prod.ext e f
  · intro x hx
    exact ⟨(P.extreme _ (first hx.1) _ (second hx.2)).1,window _ hx.1 _ hx.2⟩
  · intro x hx fail
    have ext := (P.extreme _ (first hx.1) _ (second hx.2)).1
    have rank := (S.flat_chord (inside (window _ hx.1 _ hx.2)) ext (1:Fin 3)).1
    have nz : (P.odd x.1).val≠0 := by intro e; simpa [e] using mem_sphere_zero_iff_norm.mp (P.odd x.1).property
    have span : ℝ ∙ (P.odd x.1).val=gapFlatSpace Ω (G 1) (P.point x.1 x.2) :=
      Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr fail)
        (by rw [finrank_span_singleton nz]; exact rank.le)
    exact P.transverse _ (first hx.1) _ (second hx.2) (span.symm ▸ P.double_mem _ (first hx.1) _ (second hx.2))

end AFEquality.Parabolic.ExtremeRulingGrid
