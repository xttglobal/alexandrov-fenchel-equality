/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawPageReturn

/-! The extreme trace and the plane function on the first coordinate axis.
The common plane at the two ends of every gap gives equal slopes there, and
continuity of the partner directions gives continuity of the scalar plane
function. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module RuledQuadric
open scoped Topology

def gapAxis (s : ℝ) := xyz s 0 0

theorem gapAxis_add (s t : ℝ) : gapAxis (s+t)=gapAxis s+gapAxis t := by
  simp [gapAxis,xyz,add_smul]

theorem gapAxis_mul (s t : ℝ) : gapAxis (s*t)=s • gapAxis t := by
  simp [gapAxis,xyz,mul_smul]

structure GapPageAxis {Ω F a R} {S : GapNullBall Ω F a R} (W : GapRulingWindow S)
    (j k : Fin 3) (K : Set (Space 3)) (h : ℝ) : Prop where
  kinds : (j=W.permutation 0 ∧ k=W.permutation 1) ∨ (j=W.permutation 1 ∧ k=W.permutation 0)
  positive : 0<h
  within : K ⊆ ball a W.radius
  center : gapAxis 0 ∈ gapGraphExtremes K Ω F j
  horizontal : (gapRuling Ω (F k) (gapAxis 0) : Set (Space 3)) = range gapAxis
  initial_plane : (gapGraphPartner Ω (F j) (gapAxis 0)).heightSlope=0
  axis_window : ∀ s ∈ Ioo (-h) h, gapAxis s ∈ K ∧
    (extremeOn Ω F (gapAxis s) → (gapUnit (gapFlatSpace Ω (F j) (gapAxis s))).val 1 ≠ 0)

theorem GapPageAxis.axis_line {Ω F a R} {S : GapNullBall Ω F a R} {W : GapRulingWindow S}
    {j k K h} (P : GapPageAxis W j k K h) (s : ℝ) (hs : gapAxis s ∈ K) :
    (gapRuling Ω (F k) (gapAxis s) : Set (Space 3))=range gapAxis := by
  have x := P.within P.center.1
  have onLine : gapAxis s ∈ gapRuling Ω (F k) (gapAxis 0) :=
    (Set.ext_iff.mp P.horizontal _).mpr (mem_range_self s)
  rw [S.ruling_at (W.inside x) P.center.2.1 k onLine (W.within_chord x (P.within hs)),P.horizontal]

theorem GapPageAxis.plane_at {Ω F a R} {S : GapNullBall Ω F a R} {W : GapRulingWindow S}
    {j k K h} (P : GapPageAxis W j k K h) {s : ℝ} (hs : gapAxis s ∈ gapGraphExtremes K Ω F j) :
    ∀ w, w ∈ gapTangentPlane Ω F j k (gapAxis s) ↔ w 2=gapTraceSlope (gapGraphPartner Ω (F j)) s*w 1 :=
  gapTangentPlane_graph_equation s _ (P.axis_line s hs.1)
    (S.graph_range (W.inside (P.within hs.1)) hs.2.1 hs.2.2).symm

theorem GapPageAxis.trace_ends {Ω F a R} {S : GapNullBall Ω F a R} {W : GapRulingWindow S}
    {j k K h} (P : GapPageAxis W j k K h) :
    let T := gapAxisTrace (gapGraphExtremes K Ω F j) h
    let θ := gapTraceSlope (gapGraphPartner Ω (F j))
    ∀ s ∈ T, ∀ t ∈ T, s<t → Disjoint (Ioo s t) T → θ s=θ t := by
  intro T θ s hs t ht st empty
  let m := gapAxis ((s+t)/2)
  let d := gapAxis ((t-s)/2)
  have lo : m-d=gapAxis s := sub_eq_iff_eq_add.mpr (by
    rw [← gapAxis_add]; congr 1; dsimp [m]; congr 1 <;> ring)
  have hi : m+d=gapAxis t := by dsimp only [m,d]; rw [← gapAxis_add]; congr 1; ring
  have nz : d≠0 := by
    intro eq
    have val := congrArg (fun w : Space 3 => w 0) eq
    have zip : (t-s)/2=0 := by simpa [d,gapAxis] using val
    linarith
  have kinds : (k=W.permutation 0 ∧ j=W.permutation 1) ∨ (k=W.permutation 1 ∧ j=W.permutation 0) := by
    rcases P.kinds with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> tauto
  have base : d ∈ gapFlatSpace Ω (F k) (m-d) := by
    have line := (Set.ext_iff.mp (P.axis_line s hs.2.1) m).mpr (mem_range_self _)
    have mem := AffineSubspace.mem_mk'.mp line
    rw [← lo] at mem
    simpa only [vsub_eq_sub,sub_sub_cancel] using mem
  have G := W.gap_segment kinds nz (lo.symm ▸ P.within hs.2.1) (hi.symm ▸ P.within ht.2.1)
    (lo.symm ▸ hs.2.2.1) (hi.symm ▸ ht.2.2.1) base (fun u hu => by
      let b := (s+t)/2+u*((t-s)/2)
      have sb : s<b := by dsimp [b]; nlinarith [mul_pos (sub_pos.mpr st) (show 0<u+1 by linarith [hu.1])]
      have bt : b<t := by dsimp [b]; nlinarith [mul_pos (sub_pos.mpr st) (sub_pos.mpr hu.2)]
      have bh : b ∈ Ioo (-h) h := ⟨hs.1.1.trans sb,bt.trans ht.1.2⟩
      have rep : m+u • d=gapAxis b := by rw [gapAxis_add,gapAxis_mul]
      intro e
      have eb : extremeOn Ω F (gapAxis b) := rep ▸ e
      exact disjoint_left.mp empty ⟨sb,bt⟩ ⟨bh,(P.axis_window b bh).1,eb,(P.axis_window b bh).2 eb⟩)
  have same := G.common_plane_contact.1
  rw [lo,hi] at same
  have reorder (x) : gapTangentPlane Ω F k j x=gapTangentPlane Ω F j k x := by simp only [gapTangentPlane,sup_comm]
  rw [reorder _,reorder _] at same
  let w := xyz 0 1 (θ s)
  have inS : w ∈ gapTangentPlane Ω F j k (gapAxis s) := (P.plane_at hs.2 w).mpr (by simp [w,θ])
  have val := (P.plane_at ht.2 w).mp (same ▸ inS)
  simpa [w,θ] using val

theorem GapPageAxis.plane_trace {Ω F a R} {S : GapNullBall Ω F a R} {W : GapRulingWindow S}
    {j k K h} (P : GapPageAxis W j k K h)
    (variation : ∀ s ∈ gapAxisTrace (gapGraphExtremes K Ω F j) h, ∀ δ>0,
      ∃ w ∈ ball (gapAxis s) δ, w ∈ gapRuling Ω (F k) (gapAxis s) ∧ extremeOn Ω F w ∧
        gapTangentPlane Ω F j k w ≠ gapTangentPlane Ω F j k (gapAxis s)) :
    GapPlaneTrace (gapAxisTrace (gapGraphExtremes K Ω F j) h) (gapTraceSlope (gapGraphPartner Ω (F j))) h := by
  let E := gapGraphExtremes K Ω F j
  let T := gapAxisTrace E h
  let θ := gapTraceSlope (gapGraphPartner Ω (F j))
  have param (s : ℝ) : gapAxis 0+s • gapAxis 1=gapAxis s := by
    rw [← gapAxis_mul,← gapAxis_add,zero_add,mul_one]
  have dir : gapAxis 1 ∈ gapFlatSpace Ω (F k) (gapAxis 0) := by
    have mem := AffineSubspace.mem_mk'.mp ((Set.ext_iff.mp P.horizontal _).mpr (mem_range_self 1))
    simpa [gapAxis,xyz] using mem
  refine ⟨⟨⟨neg_lt_zero.mpr P.positive,P.positive⟩,P.center⟩,P.initial_plane,?_,?_,P.trace_ends,?_⟩
  · intro b hb
    have window {t} (ht : t ∈ Icc 0 b) : t ∈ Ioo (-h) h :=
      ⟨(neg_lt_zero.mpr P.positive).trans_le ht.1,ht.2.trans_lt hb.2⟩
    have nz : gapAxis 1 ≠ 0 := by intro eq; have e := congrArg (fun z : Space 3 => z 0) eq; simpa [gapAxis] using e
    have own := P.within P.center.1
    have closed := S.closed_trace (W.inside own) P.center.2.1 k dir nz (isClosed_Icc (a := 0) (b := b))
      (fun t ht => (param t).symm ▸ W.within_chord own (P.within (P.axis_window t (window ht)).1))
    have eq : Icc 0 b ∩ {t | extremeOn Ω F (gapAxis 0+t • gapAxis 1)} = Icc 0 b ∩ T := by
      ext t
      change (_ ∧ extremeOn Ω F _) ↔ _ ∧ t ∈ T
      rw [param]
      exact ⟨fun ⟨ht,ex⟩ => ⟨ht,window ht,(P.axis_window t (window ht)).1,ex,(P.axis_window t (window ht)).2 ex⟩,
        fun ⟨ht,e⟩ => ⟨ht,e.2.2.1⟩⟩
    exact isCompact_Icc.of_isClosed_subset (eq ▸ closed) inter_subset_left
  · intro t ht
    have raw := S.slope_continuity (W.inside (P.within ht.2.1)) ht.2.2.1 j
      (LinearIsometryEquiv.refl ℝ (Space 3)) 2 1 ht.2.2.2
    have c : Continuous gapAxis := by unfold gapAxis xyz; fun_prop
    exact raw.comp (f := gapAxis) c.continuousWithinAt (fun s (hs : s ∈ T) => hs.2.2.1)
  · rintro b c ⟨s,hs,mem⟩ incl
    let δ := min (s-b) (c-s)
    have pos : 0<δ := lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)
    obtain ⟨w,hw,onLine,ex,ne⟩ := variation s mem δ pos
    obtain ⟨t,et⟩ := (Set.ext_iff.mp (P.axis_line s mem.2.1) _).mp onLine
    subst w
    have small : |t-s|<δ := by simpa only [Metric.mem_ball,gapAxis,gap_axis_distance] using hw
    have inside : t ∈ Ioo b c := ⟨by linarith [(abs_lt.mp small).1,min_le_left (s-b) (c-s)],
      by linarith [(abs_lt.mp small).2,min_le_right (s-b) (c-s)]⟩
    have th := incl inside
    have mt : t ∈ T := ⟨th,(P.axis_window t th).1,ex,(P.axis_window t th).2 ex⟩
    refine ⟨t,⟨inside,mt⟩,s,⟨hs,mem⟩,fun eq => ne ?_⟩
    ext p
    rw [P.plane_at mt.2,P.plane_at mem.2,eq]

end AFEquality.Parabolic
