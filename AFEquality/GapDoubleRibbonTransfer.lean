/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawStrip

/-! A partner flat which stays in a fixed plane at extreme points of an axial chord also stays in that plane across every intervening one-ended gap. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module RuledQuadric

theorem GapNullBall.alignment_on_chord {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x ∈ ball a R) (ex : extremeOn Ω F x) (j k : Fin 3)
    (different : gapFlatSpace Ω (F j) x ≠ gapFlatSpace Ω (F k) x)
    (H : Submodule ℝ (Space 3)) (base : gapFlatSpace Ω (F j) x ≤ H)
    {r : ℝ} (rp : 0<r) (room : 2*r ≤ R-dist x a)
    (aligned : ∀ b ∈ ball x r, b ∈ gapRuling Ω (F j) x → extremeOn Ω F b → gapFlatSpace Ω (F k) b ≤ H) :
    ∀ y ∈ ball x r, y ∈ gapRuling Ω (F j) x → gapFlatSpace Ω (F k) y ≤ H := by
  intro y yb line
  by_cases ey : extremeOn Ω F y
  · exact aligned y yb line ey
  let v := y-x
  let T := gapFlatSpace Ω (F j) x
  let P (t : ℝ) := x+t • v
  have val : P 1=y := by simp [P,v,add_comm]
  have nv : v≠0 := by intro h; exact ey ((sub_eq_zero.mp h).symm ▸ ex)
  have vt : v∈T := AffineSubspace.mem_mk'.mp line
  have yn : ‖v‖<r := mem_ball_iff_norm.mp yb
  have bound (t : ℝ) (ht : t ∈ Icc 0 1) : dist (P t) x<r := by
    change dist (x+t • v) x<r
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt yn
  have near (t : ℝ) (ht : t∈Icc 0 1) : dist (P t) x<R-dist x a := by linarith [bound t ht]
  have axial (t : ℝ) : P t ∈ gapRuling Ω (F j) x := AffineSubspace.mem_mk'.mpr (by
    change (x+t • v)-x∈T; rw [add_sub_cancel_left]; exact T.smul_mem _ vt)
  let E := Icc (0:ℝ) 1 ∩ {t : ℝ | extremeOn Ω F (P t)}
  have compact : IsCompact E := isCompact_Icc.of_isClosed_subset (S.closed_trace hx ex j vt nv isClosed_Icc near) inter_subset_left
  have ne : E.Nonempty := ⟨0,⟨le_rfl,zero_le_one⟩,by simpa [P] using ex⟩
  obtain ⟨t,ht,maximum⟩ := compact.exists_isMaxOn ne continuous_id.continuousOn
  let b := P t
  have eb : extremeOn Ω F b := ht.2
  have small : t<1 := lt_of_le_of_ne ht.1.2 (by rintro rfl; exact ey (val ▸ eb))
  have gap (s : ℝ) (ts : t<s) (s1 : s<1) : ¬extremeOn Ω F (P s) :=
    fun he => ts.not_ge (maximum (show s∈E from ⟨⟨ht.1.1.trans ts.le,s1.le⟩,he⟩))
  let m := P ((1+t)/2)
  let d := ((1-t)/2) • v
  let u := fun z : ℝ => (1+t)/2+z*((1-t)/2)
  have param (z : ℝ) : m+z • d=P (u z) := by dsimp [m,P,d,u]; module
  have dp : 0<(1-t)/2 := by linarith
  have bounds (z : ℝ) (hz : z∈Icc (-1:ℝ) 1) : u z∈Icc t 1 := by
    constructor
    · dsimp [u]; linarith [mul_le_mul_of_nonneg_right hz.1 dp.le]
    · dsimp [u]; linarith [mul_le_mul_of_nonneg_right hz.2 dp.le]
  have strict (z : ℝ) (hz : z∈Ioo (-1:ℝ) 1) : u z∈Ioo t 1 := by
    constructor
    · dsimp [u]; linarith [mul_lt_mul_of_pos_right hz.1 dp]
    · dsimp [u]; linarith [mul_lt_mul_of_pos_right hz.2 dp]
  have domain (z : ℝ) (hz : z∈Icc (-1:ℝ) 1) : m+z • d∈Ω := by
    rw [param]
    obtain ⟨lo,hi⟩ := bounds z hz
    exact S.contains (ball_subset_closedBall (show P (u z)∈ball a R from
      (dist_triangle _ x a).trans_lt (by linarith [near (u z) ⟨ht.1.1.trans lo,hi⟩])))
  have direction (z : ℝ) (hz : z∈Ioo (-1:ℝ) 1) : d∈gapFlatSpace Ω (F k) (m+z • d) := by
    rw [param]
    obtain ⟨lo,hi⟩ := strict z hz
    have mem := S.nonextreme_on_chord hx ex j (axial (u z)) (near _ ⟨ht.1.1.trans lo.le,hi.le⟩) (gap _ lo hi) k vt
    exact (gapFlatSpace Ω (F k) _).smul_mem _ mem
  obtain ⟨p,pl,pr,_,_,_⟩ := gap_contact_across S.open_domain (S.convex k) m d domain direction
  have mb : m-d=b := by dsimp [b,m,d,P]; module
  have my : m+d=y := by rw [←val]; dsimp [m,P,d]; module
  rw [mb] at pl
  rw [my] at pr
  let C := contactSet Ω (F k) p
  let cv := convex_contactSet (S.convex k) p
  have flat (z : Space 3) (cz : z∈C) : gapFlatSpace Ω (F k) z=lineGerms C cv z cz := by
    rw [gapFlatSpace,flatDirectionsOn_eq_lineGerms (S.convex k) cz.1 cz.2,Submodule.span_eq]
  obtain ⟨rj,_,along⟩ := S.flat_chord hx ex j
  have ydist : dist y x<R-dist x a := val ▸ near 1 (by constructor <;> norm_num)
  have vy := S.nonextreme_on_chord hx ex j line ydist ey k vt
  have diff : b-y=(t-1) • v := by rw [←val]; dsimp [b,P]; module
  have bface : b∈flatFace C cv y pr := ⟨pl,diff ▸ flat y pr ▸ (gapFlatSpace Ω (F k) y).smul_mem (t-1) vy⟩
  have transfer : gapFlatSpace Ω (F k) b ≤ gapFlatSpace Ω (F k) y := by
    rw [flat b pl,flat y pr]
    exact lineGerms_le_of_mem_flatFace cv pr bface
  have vspan : ℝ ∙ v=T := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr vt)
    (by rw [show finrank ℝ T=1 from rj,finrank_span_singleton nv])
  have tv : T≤gapFlatSpace Ω (F k) y := vspan ▸ (Submodule.span_singleton_le_iff_mem ..).mpr vy
  have db : dist b x<r := bound t ht.1
  have br : b∈ball a R := (dist_triangle b x a).trans_lt (by linarith [near t ht.1])
  have rev : dist x b<R-dist b a := by rw [dist_comm]; linarith [dist_triangle b x a]
  have neq := S.mixed_rulings_distinct br eb j k different rev
  have ba := axial t
  have distinct : T≠gapFlatSpace Ω (F k) b := by
    intro same
    apply neq
    exact ((AffineSubspace.mk'_eq (s:=gapRuling Ω (F j) x) ba).symm).trans
      (congrArg (AffineSubspace.mk' b) (by simpa only [gapRuling,AffineSubspace.direction_mk'] using same))
  have jk : k≠j := by rintro rfl; exact different rfl
  have fill := two_lines_fill_plane rj (S.flat_chord br eb k).1 distinct ((along y line ydist).2.2 k jk) tv transfer
  exact fill.1 ▸ sup_le base (aligned b db ba eb)

end AFEquality.Parabolic
