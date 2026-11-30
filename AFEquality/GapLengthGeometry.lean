/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthFrame

/-! Frame form of the last-level argument and the gap-length bound. The
hypotheses concern the two ruling families, strips and variation of the
plane, in the Cartesian coordinates at the start of a page. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology

def gapAxisTrace (E : Set (Space 3)) (h : ℝ) :=
  {s : ℝ | s ∈ Ioo (-h) h ∧ xyz s 0 0 ∈ E}

def gapTraceSlope (B : Space 3 → GapPartnerLine) (s : ℝ) := (B (xyz s 0 0)).heightSlope

def gapPageStarts (E : Set (Space 3)) (B : Space 3 → GapPartnerLine) :=
  {s : ℝ | ∃ ε > 0, ∀ x ∈ Ioo 0 ε, (B (xyz s 0 0)).point x ∉ E}

def gapAxialPoint (a b : Space 3 → ℝ) (p : Space 3) (s : ℝ) : Space 3 :=
  xyz s (p 1+(s-p 0)*a p) (p 2+(s-p 0)*b p)

/-- The two line families in an adapted coordinate system. The axial
family is graphed over s near the axis, and the partner family over x
at the points where it is used. -/
structure GapLengthLines (F : Fin 3 → Space 3 → ℝ) (E N : Set (Space 3))
    (B : Space 3 → GapPartnerLine) (a b : Space 3 → ℝ) (h : ℝ) : Prop where
  positive : 0 < h
  open_domain : IsOpen N
  continuous : ∀ i, ContinuousOn (F i) N
  axis_inside : ∀ s ∈ Ioo (-h) h, xyz s 0 0 ∈ N
  extreme : ∀ s ∈ gapAxisTrace E h, xyz s 0 0 ∈ Extrusion.functionExtremePoints F
  trace : GapPlaneTrace (gapAxisTrace E h) (gapTraceSlope B) h
  page : 0 ∈ gapPageStarts E B
  through_point : ∀ p ∈ E, (B p).axis (p 1) = p 0 ∧ (B p).heightAt (p 1) = p 2
  partner_cont : ∀ s ∈ gapAxisTrace E h,
    ContinuousWithinAt (fun p => (B p).axisSlope) E (xyz s 0 0) ∧
    ContinuousWithinAt (fun p => (B p).heightSlope) E (xyz s 0 0)
  axial_cont : ∀ s ∈ gapAxisTrace E h,
    ContinuousWithinAt a E (xyz s 0 0) ∧ ContinuousWithinAt b E (xyz s 0 0) ∧
    a (xyz s 0 0) = 0 ∧ b (xyz s 0 0) = 0
  axial_disjoint : ∀ p ∈ E ∩ N, p 1 ≠ 0 → ∀ k ∈ Ioo (-h) h, gapAxialPoint a b p k ≠ xyz k 0 0
  line_germs : ∀ p ∈ E ∩ N, ∀ k ∈ Ioo (-h) h, gapAxialPoint a b p k ∉ E → ∀ i,
    ∃ α β : ℝ, (fun s => F i (gapAxialPoint a b p s)) =ᶠ[𝓝 k] (fun s => α*s+β)

/-- The far-edge twist records plane variation in the common plane of
the two gap ends. The two strip conditions are the same-kind and
opposite-kind parts of the strip incidence on the rectangular window. -/
structure GapLengthPage (F : Fin 3 → Space 3 → ℝ) (E N : Set (Space 3))
    (B : Space 3 → GapPartnerLine) (a b : Space 3 → ℝ) (h : ℝ) : Prop
    extends GapLengthLines F E N B a b h where
  strip : ∀ z ∈ gapAxisTrace E h ∩ gapPageStarts E B, ∃ μ > 0,
    gapStripIncidence (B '' E) h (gapTraceSlope B z) μ ∧
    ∀ p ∈ E ∩ N, ∀ k ∈ Ioo (-h) h, ∀ x ∈ Ioo 0 μ,
      gapAxialPoint a b p k ≠ xyz k x (gapTraceSlope B z*x)
  tip_twist : ∀ z ∈ gapAxisTrace E h ∩ gapPageStarts E B,
    ∃ q ∈ E, 0 < q 1 ∧ B q = B (xyz z 0 0) ∧
      ContinuousWithinAt (fun p => (B p).axisSlope) E q ∧
      ContinuousWithinAt (fun p => (B p).heightSlope) E q ∧
      q ∈ closure {p | p ∈ E ∧ p 2 = gapTraceSlope B z*p 1 ∧ (B p).heightSlope ≠ gapTraceSlope B z}

private theorem GapLengthPage.base_intercepts {F E N B a b h}
    (P : GapLengthPage F E N B a b h) {t} (ht : t ∈ gapAxisTrace E h) :
    (B (xyz t 0 0)).axisIntercept = t ∧ (B (xyz t 0 0)).heightIntercept = 0 := by
  simpa [GapPartnerLine.axis,GapPartnerLine.heightAt] using P.through_point _ ht.2

private theorem coord_limit {p : ℕ → Space 3} {q : Space 3} (lim : Tendsto p atTop (𝓝 q)) (i : Fin 3) :
    Tendsto (fun n => p n i) atTop (𝓝 (q i)) :=
  (PiLp.continuous_apply 2 _ i).continuousAt.tendsto.comp lim

theorem GapLengthPage.tip_lines {F E N B a b h} (P : GapLengthPage F E N B a b h)
    {z} (hz : z ∈ gapAxisTrace E h ∩ gapPageStarts E B) :
    Nonempty (GapTipLines (B '' E) z (gapTraceSlope B z)) := by
  obtain ⟨q,qe,pos,eq,cs,ch,cl⟩ := P.tip_twist z hz
  obtain ⟨p,pm,lim⟩ := mem_closure_iff_seq_limit.mp cl
  have mem (n : ℕ) : p n ∈ E := (pm n).1
  have lim' := tendsto_nhdsWithin_iff.mpr ⟨lim,Eventually.of_forall mem⟩
  have slopes := cs.tendsto.comp lim'
  have base : Tendsto (fun n => (B (p n)).axisIntercept) atTop (𝓝 (B q).axisIntercept) := by
    have ov := (coord_limit lim 0).sub ((coord_limit lim 1).mul slopes)
    have eqn (w : Space 3) (hw : w ∈ E) : w 0-w 1*(B w).axisSlope = (B w).axisIntercept := by
      have ident := (P.through_point w hw).1
      unfold GapPartnerLine.axis at ident
      linarith
    rw [← eqn q qe]
    exact ov.congr fun n => eqn _ (mem n)
  refine ⟨⟨fun n => B (p n),fun n => mem_image_of_mem B (mem n),fun n => p n 1,q 1,pos,
    coord_limit lim 1,(B q).axisSlope,?_,slopes,?_,?_,fun n => (pm n).2.2⟩⟩
  · rwa [eq,(P.base_intercepts hz.1).1] at base
  · simpa [eq,gapTraceSlope,Function.comp_def] using ch.tendsto.comp lim'
  · intro n
    exact (P.through_point _ (mem n)).2.trans (pm n).2.1

theorem GapLengthPage.axial_approach {F E N B a b h}
    (P : GapLengthPage F E N B a b h) {t} (ht : t ∈ gapAxisTrace E h) (ng : t ∉ gapPageStarts E B) :
    Nonempty (GapAxialApproach F E N (B '' E) B (gapAxisTrace E h) (gapTraceSlope B) h t) := by
  let U := B (xyz t 0 0)
  have dx0 := (P.base_intercepts ht).1
  have dy0 := (P.base_intercepts ht).2
  have back (ε : ℝ) (pos : 0 < ε) : ∃ x ∈ Ioo 0 ε, U.point x ∈ E := by
    by_contra! miss
    exact ng ⟨ε,pos,miss⟩
  choose x bounds extreme using fun n : ℕ => back ((1/2 : ℝ)^n) (by positivity)
  have shrink : Tendsto x atTop (𝓝 0) := squeeze_zero (fun n => (bounds n).1.le)
    (fun n => (bounds n).2.le) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  let p (n : ℕ) := U.point (x n)
  have lim : Tendsto p atTop (𝓝 (xyz t 0 0)) := by
    refine gap_tendsto_xyz ?_ shrink ?_
    · simpa [GapPartnerLine.axis,U,dx0] using (shrink.mul_const U.axisSlope).const_add U.axisIntercept
    · simpa [GapPartnerLine.heightAt,U,dy0] using (shrink.mul_const U.heightSlope).const_add U.heightIntercept
  have restr := tendsto_nhdsWithin_iff.mpr ⟨lim,Eventually.of_forall extreme⟩
  obtain ⟨ca,cb,az,bz⟩ := P.axial_cont t ht
  let L (n : ℕ) : GapAxialLine := ⟨p n 0,x n,a (p n),b (p n)⟩
  have p1 (n) : p n 1=x n := by simp [p,GapPartnerLine.point]
  have p2 (n) : p n 2=gapTraceSlope B t*x n := by
    simp [p,U,GapPartnerLine.point,GapPartnerLine.heightAt,dy0,gapTraceSlope,mul_comm]
  have path (n) (s : ℝ) : (L n).point (gapTraceSlope B t) s = gapAxialPoint a b (p n) s := by
    simp [GapAxialLine.point,GapAxialLine.x,GapAxialLine.y,gapAxialPoint,L,p1,p2]
  have anchor (n) : gapAxialPoint a b (p n) (p n 0) = p n := by
    ext i
    fin_cases i <;> simp [gapAxialPoint]
  have near : ∀ᶠ n in atTop, p n ∈ E ∩ N :=
    (Eventually.of_forall extreme).and (lim (P.open_domain.mem_nhds (P.axis_inside t ht.1)))
  obtain ⟨μ,pos,_,opp⟩ := P.strip 0 ⟨P.trace.center,P.page⟩
  refine ⟨⟨L,by simpa [L] using coord_limit lim 0,shrink,fun n => (bounds n).1,
    by simpa [L,az,Function.comp_def] using ca.tendsto.comp restr,
    by simpa [L,bz,Function.comp_def] using cb.tendsto.comp restr,
    fun n => ?_,?_,⟨μ,pos,?_⟩,?_⟩⟩
  · rw [path,show (L n).t=p n 0 from rfl,anchor]
    exact extreme n
  · filter_upwards [near] with n mem
    intro k hk y x0
    apply P.axial_disjoint _ mem (p1 n ▸ (bounds n).1.ne') k hk
    rw [← path]
    simp [GapAxialLine.point,x0,y]
  · filter_upwards [near] with n mem
    intro k hk y small
    apply opp _ mem k hk _ small
    rw [← path,P.trace.zero,zero_mul]
    simp [GapAxialLine.point,y]
  · filter_upwards [near] with n mem
    simpa only [path] using P.line_germs _ mem

/-- The last-level argument in the Cartesian frame at a page. -/
theorem GapLengthPage.one_side_empty {F E N B a b h} (P : GapLengthPage F E N B a b h) :
    Disjoint (Ioo (-h) 0) (gapAxisTrace E h) ∨ Disjoint (Ioo 0 h) (gapAxisTrace E h) := by
  obtain ⟨μ,pos,win,_⟩ := P.strip 0 ⟨P.trace.center,P.page⟩
  rw [P.trace.zero] at win
  apply one_side_empty_of_page_order P.positive P.trace (G := gapPageStarts E B)
  · apply no_open_gap_starts P.trace (B '' E)
    · intro z hz
      obtain ⟨m,mp,window,_⟩ := P.strip z hz
      exact ⟨m,mp,window⟩
    · exact fun _ hz => P.tip_lines hz
  · intro σ sign t ht ng up w hw tw right s hs st
    let A := (P.axial_approach ht ng).some
    have hits (z) (hz : z ∈ gapAxisTrace E h) :=
      A.partner_hits P.open_domain P.continuous P.axis_inside P.extreme
        (fun p hp => ⟨mem_image_of_mem B hp,P.through_point p hp⟩)
        (fun v hv => ⟨(P.partner_cont v hv).1,(P.partner_cont v hv).2,rfl⟩) hz hz.1
    have nz : σ ≠ 0 := by rcases sign with rfl | rfl <;> norm_num
    exact A.signed_order hits (fun _ hz => hz.1) ht pos win nz up hw hs st tw right

/-- A Cartesian frame whose s-axis parametrizes the given trace by
signed arclength. The trace may continue beyond the open window. -/
def HasGapLengthPage (T : Set ℝ) (h : ℝ) : Prop :=
  ∃ F E N B a b, GapLengthPage F E N B a b h ∧
    gapAxisTrace E h = Ioo (-h) h ∩ T

theorem HasGapLengthPage.one_side_empty {T : Set ℝ} {h : ℝ} (P : HasGapLengthPage T h) :
    Disjoint (Ioo (-h) 0) T ∨ Disjoint (Ioo 0 h) T := by
  obtain ⟨F,E,N,B,a,b,frame,eq⟩ := P
  have pos := frame.positive
  have sides := frame.one_side_empty
  rw [eq] at sides
  rcases sides with l | r
  · exact Or.inl (disjoint_left.mpr fun _ hs ht => disjoint_left.mp l hs
      ⟨⟨hs.1,hs.2.trans pos⟩,ht⟩)
  · exact Or.inr (disjoint_left.mpr fun _ hs ht => disjoint_left.mp r hs
      ⟨⟨(neg_lt_zero.mpr pos).trans hs.1,hs.2⟩,ht⟩)

/-- The gap-length bound, in the form of the hypothesis of
`line_no_gap_of_two_scales`. The pages concern the two
partner traces in opposite order. Their common scale h comes from
the standing frame window; no gap-size estimate is an input. -/
theorem gap_length_from_partner_frames {T U : Set ℝ} {h : ℝ} (hp : 0 < h)
    (perfect : ∀ δ > 0, ∃ z ∈ T, z ≠ 0 ∧ |z| < δ)
    (pageOnT : (∃ ε > 0, ∀ s ∈ Ioo 0 ε, s ∉ T) → HasGapLengthPage U h)
    (pageOnU : (∃ ε > 0, Disjoint (Ioo (-ε) 0) U ∨ Disjoint (Ioo 0 ε) U) →
      HasGapLengthPage T h)
    (gap : ∃ ε > 0, ∀ s ∈ Ioo 0 ε, s ∉ T) : ∀ s ∈ Ioo 0 h, s ∉ T := by
  obtain ⟨ε,pos,empty⟩ := gap
  have emptyAtH := oriented_gap_length_of_partner_pages hp perfect
    ⟨ε,pos,disjoint_left.mpr (fun {s} => empty s)⟩
    (fun _ => (pageOnT ⟨ε,pos,empty⟩).one_side_empty) (fun g => (pageOnU g).one_side_empty)
  exact fun _ hs => disjoint_left.mp emptyAtH hs

end AFEquality.Parabolic
