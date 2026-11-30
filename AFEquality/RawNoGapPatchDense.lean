/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RawNoGapPatchClosed
import AFEquality.RawNoGapPatchBaire
import AFEquality.GapLengthRawSlopes

/-! Near every extreme point of an entry ruling, choose three close
extremes on that same line. The middle point has a short return in both
directions. A Baire intersection makes all scales work at one center. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module Filter RuledQuadric
open scoped Topology

private theorem three_ordered {A : Set ℝ} {a b c : ℝ} (ha : a∈A) (hb : b∈A) (hc : c∈A)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ∃ l∈A, ∃ m∈A, ∃ h∈A, l<m ∧ m<h := by
  rcases lt_or_gt_of_ne ab with ab|ab
  · by_cases h : b<c
    · exact ⟨a,ha,b,hb,c,hc,ab,h⟩
    · by_cases k : a<c
      · exact ⟨a,ha,c,hc,b,hb,k,by grind⟩
      · exact ⟨c,hc,a,ha,b,hb,by grind,ab⟩
  · by_cases h : a<c
    · exact ⟨b,hb,a,ha,c,hc,ab,h⟩
    · by_cases k : b<c
      · exact ⟨b,hb,c,hc,a,ha,k,by grind⟩
      · exact ⟨c,hc,b,hb,a,ha,by grind,ab⟩

/-- Density of the complement of the long gaps of an individual entry.
Only nonisolation on that entry ruling is used. -/
theorem GapNullBall.dense_short_returns {Ω F b R} (S : GapNullBall Ω F b R) {c ℓ : ℝ}
    (hp : 0<ℓ) (room : c+ℓ≤R) (j : Fin 3)
    (perfect : ∀ x∈ball b c, extremeOn Ω F x →
      x∈closure (({z | extremeOn Ω F z} ∩ (gapRuling Ω (F j) x : Set (Space 3))) \ {x})) :
    Dense (rawGapStarts Ω F (b:=b) (c:=c) j ℓ)ᶜ := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε ep
  let δ := min ε (min (c-dist x.val b) ℓ)/4
  have cp : 0<c-dist x.val b := sub_pos.mpr x.property.2
  have dp : 0<δ := div_pos (lt_min ep (lt_min cp hp)) (by norm_num)
  have dε : 4*δ≤ε := by dsimp [δ]; linarith [min_le_left ε (min (c-dist x.val b) ℓ)]
  have dc : 4*δ≤c-dist x.val b := by dsimp [δ]; linarith [(min_le_right ε _).trans (min_le_left (c-dist x.val b) ℓ)]
  have dℓ : 4*δ≤ℓ := by dsimp [δ]; linarith [(min_le_right ε _).trans (min_le_right (c-dist x.val b) ℓ)]
  have xR : x.val∈ball b R := (ball_subset_ball (by linarith : c≤R)) x.property.2
  let T := gapFlatSpace Ω (F j) x.val
  let v := gapUnit T
  have rank := (S.flat_chord xR x.property.1 j).1
  have flat : v.val∈T := gapUnit_mem rank
  have vn : v.val≠0 := by intro eq; simpa [eq] using mem_sphere_zero_iff_norm.mp v.property
  have span : ℝ ∙ v.val=T := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr flat)
    (by rw [finrank_span_singleton vn]; exact rank.le)
  let p (t : ℝ) := x.val+t • v.val
  have acc (u : ℝ) (up : 0<u) : ∃ s : ℝ, s≠0 ∧ |s|<u ∧ extremeOn Ω F (p s) := by
    obtain ⟨w,⟨⟨we,wl⟩,out⟩,close⟩ := Metric.mem_closure_iff.mp (perfect x.val x.property.2 x.property.1) u up
    have dir : w-x.val∈T := AffineSubspace.mem_mk'.mp wl
    obtain ⟨s,eq⟩ := Submodule.mem_span_singleton.mp (span.symm ▸ dir)
    have value : p s=w := by dsimp [p]; rw [eq,add_sub_cancel]
    refine ⟨s,?_,?_,value.symm ▸ we⟩
    · rintro rfl
      exact out (by simpa [p] using value.symm)
    · rw [← raw_unit_dist x.val v s]
      change dist (p s) x.val<u
      rwa [value,dist_comm]
  obtain ⟨s,sn,sd,se⟩ := acc δ dp
  obtain ⟨t,tn,td,te⟩ := acc (min δ |s|) (lt_min dp (abs_pos.mpr sn))
  let A := {t : ℝ | |t|<δ ∧ extremeOn Ω F (p t)}
  have at0 : (0:ℝ)∈A := ⟨by simpa using dp,by simpa [p] using x.property.1⟩
  have st : s≠t := by
    rintro rfl
    exact (lt_irrefl _) (td.trans_le (min_le_right ..))
  obtain ⟨l,hl,m,hm,h,hh,lm,mh⟩ := three_ordered at0 (show s∈A from ⟨sd,se⟩)
    (show t∈A from ⟨td.trans_le (min_le_left ..),te⟩) sn.symm tn.symm st
  have atM : dist (p m) x.val=|m| := raw_unit_dist .. 
  have tiny : |m|<δ := hm.1
  have mi : p m∈ball b c := mem_ball.mpr ((dist_triangle _ x.val b).trans_lt (by linarith))
  let w : rawExtremeWindow Ω F b c := ⟨p m,hm.2,mi⟩
  refine ⟨w,?_,?_⟩
  · rintro ⟨e,ef,missing⟩
    have wl : p m∈gapRuling Ω (F j) x.val := AffineSubspace.mem_mk'.mpr (by simpa [p] using T.smul_mem m flat)
    have along := (S.flat_chord xR x.property.1 j).2.choose_spec (p m) wl (by linarith [x.property.2])
    have member : e.val∈T := by
      change e.val∈gapFlatSpace Ω (F j) (p m) at ef
      rw [along.1] at ef
      exact ef
    obtain ⟨k,kv⟩ := Submodule.mem_span_singleton.mp (span.symm ▸ member)
    have unit := congrArg norm kv
    rw [norm_smul,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp v.property,mem_sphere_zero_iff_norm.mp e.property,mul_one] at unit
    have sides : k=1 ∨ k= -1 := (abs_eq (by norm_num : (0:ℝ)≤1)).mp unit
    have sl := abs_lt.mp (show |l|<δ from hl.1)
    have sm := abs_lt.mp tiny
    have sh := abs_lt.mp (show |h|<δ from hh.1)
    rcases sides with rfl|rfl
    · have eEq : e.val=v.val := by simpa using kv.symm
      apply missing (h-m) ⟨by linarith,by linarith [sh.2,sm.1]⟩
      change extremeOn Ω F (p m+(h-m) • e.val)
      rw [eEq,show p m+(h-m) • v.val=p h by dsimp [p]; module]
      exact hh.2
    · have eEq : e.val= -v.val := by simpa using kv.symm
      apply missing (m-l) ⟨by linarith,by linarith [sm.2,sl.1]⟩
      change extremeOn Ω F (p m+(m-l) • e.val)
      rw [eEq,show p m+(m-l) • (-v.val)=p l by dsimp [p]; module]
      exact hl.2
  · change dist x.val (p m)<ε
    rw [dist_comm,atM]; linarith

end AFEquality.Parabolic
