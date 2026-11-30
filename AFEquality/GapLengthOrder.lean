/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapPropagation
import Mathlib.Topology.Semicontinuity.Basic

/-! The last level point and the use of the two line families in the
gap-length bound. All coordinates on a line are measured from the gap end. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter
open scoped Topology

/-- A signed coordinate for the plane through the base line, as a function
of the signed distance along that line. Endpoints of a complementary
interval have the same plane. -/
structure GapPlaneTrace (T : Set ℝ) (θ : ℝ → ℝ) (h : ℝ) : Prop where
  center : 0 ∈ T
  zero : θ 0 = 0
  compact_segment : ∀ w ∈ Ioo 0 h, IsCompact (Icc 0 w ∩ T)
  continuous : ContinuousOn θ T
  ends : ∀ j ∈ T, ∀ k ∈ T, j < k → Disjoint (Ioo j k) T → θ j = θ k
  twist : ∀ a b, (Ioo a b ∩ T).Nonempty → Ioo a b ⊆ Ioo (-h) h →
    ∃ u ∈ Ioo a b ∩ T, ∃ v ∈ Ioo a b ∩ T, θ u ≠ θ v

/-- Use a last nonpositive level. Equal planes at the ends of gaps force
extreme points arbitrarily near that level on the right. This version
uses an arbitrary positive test level instead of choosing a sequence. -/
theorem GapPlaneTrace.left_zero_of_page_order {T G : Set ℝ} {θ : ℝ → ℝ} {h w : ℝ}
    (P : GapPlaneTrace T θ h) (hw : w ∈ Ioo 0 h) (wT : w ∈ T) (up : 0 < θ w)
    (noOpen : ∀ a b, Ioo a b ⊆ Ioo (-h) h → (Ioo a b ∩ T).Nonempty →
      ∃ t ∈ Ioo a b ∩ T, t ∉ G)
    (order : ∀ t ∈ T, t ∉ G → 0 < θ t → t < w → θ t < θ w →
      ∀ s ∈ T, s < t → 0 ≤ θ s ∧ θ s ≤ θ t) :
    ∀ s ∈ T, s < 0 → θ s = 0 := by
  let C := Icc 0 w ∩ T
  have comp : IsCompact C := P.compact_segment w hw
  have level : IsCompact (C ∩ θ ⁻¹' Iic 0) :=
    (P.continuous.mono inter_subset_right).lowerSemicontinuousOn.isCompact_inter_preimage_Iic comp 0
  have start : (0 : ℝ) ∈ C ∩ θ ⁻¹' Iic 0 :=
    ⟨⟨⟨le_rfl,hw.1.le⟩,P.center⟩,P.zero.le⟩
  obtain ⟨j,hj,maxj⟩ := level.exists_isMaxOn ⟨0,start⟩ continuous_id.continuousOn
  have j0 : 0 ≤ j := hj.1.1.1
  have jT : j ∈ T := hj.1.2
  have valj : θ j ≤ 0 := hj.2
  have jw : j < w := lt_of_le_of_ne hj.1.1.2 (fun e => (not_lt_of_ge valj) (e ▸ up))
  have positive {k : ℝ} (jk : j < k) (kw : k ≤ w) (kt : k ∈ T) : 0 < θ k := by
    by_contra! hn
    exact (not_lt_of_ge (maxj (show k ∈ C ∩ θ ⁻¹' Iic 0 from
      ⟨⟨⟨j0.trans jk.le,kw⟩,kt⟩,hn⟩))) jk
  have near (b : ℝ) (jb : j < b) (bw : b < w) : (Ioo j b ∩ T).Nonempty := by
    by_contra empty
    have comp' : IsCompact (C ∩ Icc b w) := comp.inter_right isClosed_Icc
    obtain ⟨k,hk,least⟩ := comp'.exists_isMinOn
      ⟨w,⟨⟨hw.1.le,le_rfl⟩,wT⟩,bw.le,le_rfl⟩ continuous_id.continuousOn
    have jk := jb.trans_le hk.2.1
    have gap : Disjoint (Ioo j k) T := by
      apply disjoint_left.mpr
      intro z hz zT
      by_cases zb : z < b
      · exact empty ⟨z,⟨hz.1,zb⟩,zT⟩
      · exact (not_lt_of_ge (least (show z ∈ C ∩ Icc b w from
          ⟨⟨⟨j0.trans hz.1.le,hz.2.le.trans hk.2.2⟩,zT⟩,le_of_not_gt zb,
            hz.2.le.trans hk.2.2⟩))) hz.2
    exact (positive jk hk.2.2 hk.1.2).not_ge ((P.ends j jT k hk.1.2 jk gap) ▸ valj)
  have small (ε : ℝ) (hε : 0 < ε) :
      ∃ t ∈ T, t ∉ G ∧ j < t ∧ t < w ∧ 0 < θ t ∧ θ t < min ε (θ w) := by
    obtain ⟨δ,dpos,close⟩ := (Metric.continuousWithinAt_iff.mp (P.continuous j jT))
      (min ε (θ w)) (lt_min hε up)
    obtain ⟨b,jb,bnd⟩ := exists_between (lt_min jw (show j < j+δ by linarith))
    have bw := bnd.trans_le (min_le_left ..)
    have win : Ioo j b ⊆ Ioo (-h) h := fun t ht =>
      ⟨by linarith [ht.1,hw.1,hw.2],ht.2.trans (bw.trans hw.2)⟩
    obtain ⟨t,⟨ht,tT⟩,out⟩ := noOpen j b win (near b jb bw)
    have bound := close tT (show dist t j < δ by
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ht.1)]
      linarith [bnd.trans_le (min_le_right w (j+δ)),ht.2])
    rw [Real.dist_eq,abs_lt] at bound
    exact ⟨t,tT,out,ht.1,ht.2.trans bw,positive ht.1 (ht.2.trans bw).le tT,by linarith [bound.2]⟩
  intro s sT hs
  have squeeze (ε : ℝ) (hε : 0 < ε) : 0 ≤ θ s ∧ θ s < ε := by
    obtain ⟨t,tT,ng,jt,tw,tp,ts⟩ := small ε hε
    have trap := order t tT ng tp tw (ts.trans_le (min_le_right ..)) s sT (by linarith)
    exact ⟨trap.1,trap.2.trans_lt (ts.trans_le (min_le_left ..))⟩
  exact le_antisymm (le_of_not_gt fun hp => (squeeze _ hp).2.false) (squeeze 1 one_pos).1

/-- The last-level argument. A nonzero plane on the positive side can be
read in either orientation of the transverse coordinate. The last-level
argument forces constancy on the negative side, contradicting the local
twist there. -/
theorem one_side_empty_of_page_order {T G : Set ℝ} {θ : ℝ → ℝ} {h : ℝ}
    (hp : 0 < h) (P : GapPlaneTrace T θ h)
    (noOpen : ∀ a b, Ioo a b ⊆ Ioo (-h) h → (Ioo a b ∩ T).Nonempty →
      ∃ t ∈ Ioo a b ∩ T, t ∉ G)
    (order : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ t ∈ T, t ∉ G →
      0 < σ * θ t → ∀ w ∈ T, t < w → σ * θ t < σ * θ w →
      ∀ s ∈ T, s < t → 0 ≤ σ * θ s ∧ σ * θ s ≤ σ * θ t) :
    Disjoint (Ioo (-h) 0) T ∨ Disjoint (Ioo 0 h) T := by
  by_contra! miss
  obtain ⟨_,hleft⟩ := not_disjoint_iff_nonempty_inter.mp miss.1
  have neg : (Ioo (-h) 0 ∩ T).Nonempty := ⟨_,hleft⟩
  have pos := not_disjoint_iff_nonempty_inter.mp miss.2
  obtain ⟨u,hu,v,hv,ne⟩ := P.twist 0 h pos (Ioo_subset_Ioo (by linarith) le_rfl)
  obtain ⟨w,hw,nz⟩ : ∃ w ∈ Ioo 0 h ∩ T, θ w ≠ 0 := by
    by_cases z : θ u = 0
    · exact ⟨v,hv,fun hv => ne (z.trans hv.symm)⟩
    · exact ⟨u,hu,z⟩
  obtain ⟨σ,hσ,up⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * θ w := by
    rcases lt_or_gt_of_ne nz with hn | hpos
    · exact ⟨-1,Or.inr rfl,by linarith⟩
    · exact ⟨1,Or.inl rfl,by simpa⟩
  have nzσ : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have Q : GapPlaneTrace T (fun s => σ * θ s) h :=
    { center := P.center
      zero := by rw [P.zero,mul_zero]
      compact_segment := P.compact_segment
      continuous := continuousOn_const.mul P.continuous
      ends := fun j hj k hk lt gap => congrArg (σ * ·) (P.ends j hj k hk lt gap)
      twist := by
        intro a b meet inside
        obtain ⟨c,hc,d,hd,neq⟩ := P.twist a b meet inside
        exact ⟨c,hc,d,hd,fun eq => neq (mul_left_cancel₀ nzσ eq)⟩ }
  have vanish := Q.left_zero_of_page_order hw.1 hw.2 up noOpen
    (fun t ht ng tp tw less => order σ hσ t ht ng tp w hw.2 tw less)
  obtain ⟨c,hc,d,hd,diff⟩ := Q.twist _ _ neg (Ioo_subset_Ioo le_rfl hp.le)
  exact diff ((vanish c hc.2 hc.1.2).trans (vanish d hd.2 hd.1.2).symm)

/-- The gap-length bound. Apply the last-level argument to each family
in succession. Perfectness along the initial line fixes the orientation
of the second empty side. -/
theorem oriented_gap_length_of_partner_pages {T U : Set ℝ} {h : ℝ} (hp : 0 < h)
    (acc : ∀ δ > 0, ∃ t ∈ T, t ≠ 0 ∧ |t| < δ)
    (gap : ∃ ε > 0, Disjoint (Ioo 0 ε) T)
    (forward : (∃ ε > 0, Disjoint (Ioo 0 ε) T) →
      Disjoint (Ioo (-h) 0) U ∨ Disjoint (Ioo 0 h) U)
    (backward : (∃ ε > 0, Disjoint (Ioo (-ε) 0) U ∨ Disjoint (Ioo 0 ε) U) →
      Disjoint (Ioo (-h) 0) T ∨ Disjoint (Ioo 0 h) T) :
    Disjoint (Ioo 0 h) T := by
  rcases backward ⟨h,hp,forward gap⟩ with left | right
  · obtain ⟨ε,hε,empty⟩ := gap
    obtain ⟨t,tT,nz,small⟩ := acc (min h ε) (lt_min hp hε)
    rcases lt_or_gt_of_ne nz with neg | pos
    · have lt := (abs_lt.mp small).1
      exact False.elim (disjoint_left.mp left
        ⟨by linarith [min_le_left h ε],neg⟩ tT)
    · exact False.elim (disjoint_left.mp empty
        ⟨pos,(le_abs_self t).trans_lt (small.trans_le (min_le_right ..))⟩ tT)
  · exact right

end AFEquality.Parabolic
