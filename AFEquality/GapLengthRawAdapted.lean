/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawPhysicalFrame
import AFEquality.GapLengthRawAlignedPage

/-! Euclidean page coordinates at a gap. The axial and positive
return directions determine the frame, and the arclength gap
gives the initial one-sided gap in the transverse coordinate. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module Extrusion RuledQuadric
open scoped Topology RealInnerProductSpace

def gapFrameUnit (A : Space 3 ≃ₗᵢ[ℝ] Space 3) (u : Sphere 3) : Sphere 3 :=
  ⟨A u.val,mem_sphere_zero_iff_norm.mpr (by rw [A.norm_map]; exact mem_sphere_zero_iff_norm.mp u.property)⟩

theorem gap_unit_span {U : Submodule ℝ (Space 3)} (rk : finrank ℝ U=1) {v : Sphere 3} (mem : v.val ∈ U) :
    ℝ ∙ v.val=U := by
  have nz : v.val≠0 := fun e => by simpa [e] using mem_sphere_zero_iff_norm.mp v.property
  exact Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr mem)
    (by rw [rk,finrank_span_singleton nz])

/-- The local input supplied by accumulation on odd rulings and tangent-plane
variation on double rulings, for arbitrary coordinates and either ordering of
two distinct entry directions. -/
def GapRulingPlaneVariation : Prop :=
  ∀ {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}, x ∈ ball a R → extremeOn Ω F x →
    ∀ j k : Fin 3, gapFlatSpace Ω (F j) x ≠ gapFlatSpace Ω (F k) x → ∀ δ>0,
    ∃ w ∈ ball x δ, w ∈ gapRuling Ω (F j) x ∧ extremeOn Ω F w ∧
      gapTangentPlane Ω F j k w ≠ gapTangentPlane Ω F j k x

set_option maxHeartbeats 800000 in
theorem GapRulingWindow.adapted_page {Ω F b R} {S : GapNullBall Ω F b R} (W : GapRulingWindow S)
    (vary : GapRulingPlaneVariation) (j k : Fin 3)
    (kinds : (j=W.permutation 0 ∧ k=W.permutation 1) ∨ (j=W.permutation 1 ∧ k=W.permutation 0))
    {κ η h ℓ : ℝ} (hp : 0<h) (inner : h≤η/16) (outer : η≤κ/8) (window : κ<W.radius)
    (scale : h≤W.edgeRadius/5) (length : ℓ≤W.edgeRadius/8) (short : ℓ≤κ/4)
    (G : Fin 3 → Space 3 → ℝ) (cont : ∀ i, Continuous (G i)) (agree : ∀ i, EqOn (G i) (F i) (ball b R))
    (ext : ∀ x ∈ ball b R, extremeOn Ω F x → x ∈ functionExtremePoints G)
    (back : ∀ x ∈ ball b η, extremeOn Ω F x → ∀ v : Sphere 3, v.val ∈ gapFlatSpace Ω (F j) x →
      ∃ t ∈ Ioo 0 ℓ, extremeOn Ω F (x+t • v.val))
    {p : Space 3} (near : dist p b<η/4) (ep : extremeOn Ω F p) (d v : Sphere 3)
    (axial : d.val ∈ gapFlatSpace Ω (F k) p) (positive : v.val ∈ gapFlatSpace Ω (F j) p)
    (angles : ∀ x ∈ closedBall b κ, extremeOn Ω F x →
      (∀ u : Sphere 3, u.val ∈ gapFlatSpace Ω (F k) x → 1/2 < |⟪u.val,d.val⟫|) ∧
      (∀ u : Sphere 3, u.val ∈ gapFlatSpace Ω (F j) x → gapTransversePairing d.val v.val u.val≠0))
    (start : ∃ ε : ℝ, 0<ε ∧ ∀ t ∈ Ioo 0 ε, ¬extremeOn Ω F (p+t • v.val)) :
    Nonempty (RulingPageCoordinates G {x | extremeOn Ω F x} p d.val h) := by
  have pw : p ∈ ball b W.radius := show dist p b<W.radius by linarith
  have diff (x) (hx : x ∈ ball b W.radius) (ex : extremeOn Ω F x) :
      gapFlatSpace Ω (F j) x ≠ gapFlatSpace Ω (F k) x := by
    rcases kinds with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (W.labels x hx ex).2
    · exact (W.labels x hx ex).2.symm
  have sp := gap_unit_span (S.flat_chord (W.inside pw) ep k).1 axial
  have sv := gap_unit_span (S.flat_chord (W.inside pw) ep j).1 positive
  have transverse : v.val ∉ (ℝ ∙ d.val : Submodule ℝ (Space 3)) := by
    intro h
    have le := (Submodule.span_singleton_le_iff_mem ..).mpr (sp ▸ h)
    exact diff p pw ep (Submodule.eq_of_le_of_finrank_le (sv ▸ le)
      (by rw [(S.flat_chord (W.inside pw) ep k).1,(S.flat_chord (W.inside pw) ep j).1]))
  obtain ⟨A,da,α,β,bp,va⟩ := exists_ruling_page_axes d v transverse
  change A (gapAxis 1)=d.val at da
  let e := gapPageFrame p A
  let a := e.symm b
  let U := e ⁻¹' Ω
  let f (i : Fin 3) := F i ∘ e
  let B (i : Fin 3) (z : Space 3) := G i (p+A z)
  let Sf : GapNullBall U f a R := (S.in_frame e).1
  let V : GapRulingWindow Sf := W.in_frame p A
  have mapsDist (z : Space 3) : dist (e z) b=dist z a := by simpa [a] using e.dist_map z (e.symm b)
  have origin : e 0 = p := by simp [e]
  have size : ‖a‖=dist p b := by simpa [origin] using (mapsDist 0).symm
  have into {z : Space 3} (hz : z ∈ ball a R) : e z ∈ ball b R := mem_ball.mpr ((mapsDist z).symm ▸ mem_ball.mp hz)
  have equiv {z : Space 3} (hz : z ∈ ball a R) : extremeOn U f z ↔ extremeOn Ω F (e z) :=
    (S.in_frame e).2 z (S.contains (ball_subset_closedBall (into hz)))
  have maps (i z u) : u ∈ gapFlatSpace U (f i) z ↔ A u ∈ gapFlatSpace Ω (F i) (e z) := by
    simpa only [U,f,e,gapPageFrame_apply] using gapFlatSpace_frame_iff (Ω := Ω) (f := F i) p A z u
  have sub : closedBall a κ ⊆ ball a V.radius := closedBall_subset_ball window
  have zero : (0 : Space 3) ∈ closedBall a κ := by change dist 0 a≤κ; rw [dist_zero_left,size]; linarith
  have e0 : extremeOn U f 0 := (equiv (V.inside (sub zero))).mpr (origin.symm ▸ ep)
  have coords (z) (hz : z ∈ closedBall a κ) (ez : extremeOn U f z) :
      (gapUnit (gapFlatSpace U (f j) z)).val 1 ≠ 0 ∧ 1/2 < |(gapUnit (gapFlatSpace U (f k) z)).val 0| := by
    have bounds := angles (e z) (mem_closedBall.mpr ((mapsDist z).symm ▸ mem_closedBall.mp hz)) ((equiv (V.inside (sub hz))).mp ez)
    have units (i : Fin 3) := (maps i z _).mp (gapUnit_mem (Sf.flat_chord (V.inside (sub hz)) ez i).1)
    have c₁ := bounds.2 (gapFrameUnit A (gapUnit _)) (units j)
    have c₀ := bounds.1 (gapFrameUnit A (gapUnit _)) (units k)
    change gapTransversePairing d.val v.val (A _)≠0 at c₁
    rw [gap_transverse_coordinate A _ _ da va] at c₁
    change 1/2 < |⟪A _,d.val⟫| at c₀
    rw [← da,gap_axis_inner] at c₀
    exact ⟨right_ne_zero_of_mul c₁,c₀⟩
  have axis : (gapRuling U (f k) 0 : Set (Space 3))=range gapAxis := by
    ext z
    change z ∈ AffineSubspace.mk' (0 : Space 3) _ ↔ _
    rw [AffineSubspace.mem_mk',vsub_eq_sub,sub_zero,maps,origin,← sp]
    constructor
    · intro h
      obtain ⟨t,eq⟩ := Submodule.mem_span_singleton.mp h
      refine ⟨t,A.injective ?_⟩
      simpa only [← da,← A.map_smul,← gapAxis_mul,mul_one] using eq
    · rintro ⟨t,rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨t,by rw [← da,← A.map_smul,← gapAxis_mul,mul_one]⟩
  let u := gapUnit (gapFlatSpace U (f j) 0)
  have member := (maps j 0 u.val).mp (gapUnit_mem (Sf.flat_chord (V.inside (sub zero)) e0 j).1)
  rw [origin,← sv] at member
  obtain ⟨c,ce⟩ := Submodule.mem_span_singleton.mp member
  have rep : u.val=c • xyz α β 0 := A.injective (by rw [A.map_smul,va,ce])
  have cn : c≠0 := by
    rintro rfl
    have zz : u.val=0 := by simpa using rep
    simpa [zz] using mem_sphere_zero_iff_norm.mp u.property
  have graph : gapGraphPartner U (f j) 0=gapPartnerOfDirection 0 (xyz α β 0) := by
    change gapPartnerOfDirection 0 u.val=_
    rw [rep,gapPartnerOfDirection_smul _ _ cn]
  have init : (gapGraphPartner U (f j) 0).heightSlope=0 := by rw [graph]; simp [gapPartnerOfDirection]
  have localK (x : Space 3) (hx : x ∈ closedBall a κ) := V.inside (sub hx)
  have returns (z : Space 3) (hz : z ∈ ball a η) (ez : extremeOn U f z) (l : Sphere 3)
      (mem : l.val ∈ gapFlatSpace U (f j) z) : ∃ t ∈ Ioo 0 ℓ, extremeOn U f (z+t • l.val) := by
    have inK := ball_subset_closedBall (ball_subset_ball (by linarith : η≤κ) hz)
    obtain ⟨t,ht,ret⟩ := back (e z) (mem_ball.mpr ((mapsDist z).symm ▸ mem_ball.mp hz))
      ((equiv (localK z inK)).mp ez) (gapFrameUnit A l) ((maps j z _).mp mem)
    have step : dist (z+t • l.val) z=t := by simp [dist_eq_norm,norm_smul,abs_of_pos ht.1,mem_sphere_zero_iff_norm.mp l.property]
    have reach : z+t • l.val ∈ closedBall a κ := mem_closedBall.mpr ((dist_triangle _ z a).trans (by
      linarith [mem_ball.mp hz,ht.2]))
    refine ⟨t,ht,(equiv (localK _ reach)).mpr ?_⟩
    simpa [gapFrameUnit,e,map_smul,add_assoc] using ret
  obtain ⟨ε,εp,miss⟩ := start
  have rawStart : ∃ ε>0, ∀ t ∈ Ioo 0 ε, ¬extremeOn U f ((gapGraphPartner U (f j) 0).point t) := by
    let γ := min ε (η/4)
    have γp : 0<γ := lt_min εp (by linarith)
    refine ⟨γ*β,mul_pos γp bp,?_⟩
    intro t ht ex
    have pos := div_pos ht.1 bp
    have small : t/β<γ := (div_lt_iff₀ bp).mpr ht.2
    have stepBound : t/β<η/4 := small.trans_le (min_le_right ..)
    rw [graph,gapPartnerOfDirection_point _ _ (by simpa using bp.ne')] at ex
    simp only [zero_add,PiLp.zero_apply,sub_zero,xyz_second] at ex
    have phys : e ((t/β) • xyz α β 0)=p+(t/β) • v.val := by simp [e,va]
    have len : ‖xyz α β 0‖=1 := by rw [← A.norm_map,va,mem_sphere_zero_iff_norm.mp v.property]
    have reached : (t/β) • xyz α β 0 ∈ closedBall a κ := by
      apply mem_closedBall.mpr
      apply (dist_triangle _ 0 a).trans
      rw [dist_zero_right,dist_zero_left,norm_smul,Real.norm_eq_abs,abs_of_pos pos,len,mul_one,size]
      linarith
    exact miss _ ⟨pos,small.trans_le (min_le_left ..)⟩ (phys ▸ (equiv (localK _ reached)).mp ex)
  have var (x) (hx : x ∈ closedBall a κ) (ex : extremeOn U f x) (δ : ℝ) (dp : 0<δ) :
      ∃ w ∈ ball x δ, w ∈ gapRuling U (f k) x ∧ extremeOn U f w ∧
        gapTangentPlane U f k j w ≠ gapTangentPlane U f k j x := by
    have different : gapFlatSpace U (f k) x ≠ gapFlatSpace U (f j) x := by
      intro same
      apply diff (e x) (mem_ball.mpr ((mapsDist x).symm ▸ (mem_closedBall.mp hx).trans_lt window)) ((equiv (localK _ hx)).mp ex)
      ext u
      obtain ⟨l,rfl⟩ := A.surjective u
      rw [← maps j x l,← maps k x l,same]
    exact vary Sf (localK _ hx) ex k j different δ dp
  have page := V.aligned_page j k kinds hp inner outer window scale length short (size.symm ▸ near) e0 axis init
    coords returns rawStart (fun x hx ex δ dp => by
      obtain ⟨w,hw,line,ex,ne⟩ := var x hx ex δ dp
      exact ⟨w,hw,line,ex,by simpa only [gapTangentPlane,sup_comm] using ne⟩)
    B (fun i => (cont i).comp (continuous_const.add A.continuous))
    (fun i z hz => by simpa only [B,f,Function.comp_apply,e,gapPageFrame_apply] using agree i (into hz))
    (fun z hz ez => (functionExtremePoints_in_ruling_frame G p A z).mpr (by
      simpa only [e,gapPageFrame_apply] using ext (e z) (into hz) ((equiv hz).mp ez)))
  have patch : gapGraphExtremes (closedBall a κ) U f j =
      closedBall a κ ∩ (fun z => p+A z) ⁻¹' {x | extremeOn Ω F x} := by
    ext z
    exact ⟨fun h => ⟨h.1,by simpa only [mem_preimage,mem_setOf_eq,e,gapPageFrame_apply] using (equiv (localK _ h.1)).mp h.2.1⟩,
      fun h => by
        have ez := (equiv (localK _ h.1)).mpr (by simpa only [mem_preimage,mem_setOf_eq,e,gapPageFrame_apply] using h.2)
        exact ⟨h.1,ez,(coords _ h.1 ez).1⟩⟩
  refine ⟨⟨A,da,closedBall a κ,?_,_,_,_,_,patch ▸ page⟩⟩
  intro s hs
  have tri := dist_triangle (gapAxis s) 0 a
  have ax : ‖gapAxis s‖=|s| := by
    have dz : dist (gapAxis s) (gapAxis 0)=|s-0| := gap_axis_distance s 0
    simpa only [show gapAxis 0=0 by simp [gapAxis,xyz],dist_zero_right,sub_zero] using dz
  rw [dist_zero_left,dist_zero_right,ax,size] at tri
  exact mem_closedBall.mpr (by change dist (gapAxis s) a≤κ; linarith [abs_lt.mpr hs])

end AFEquality.Parabolic
