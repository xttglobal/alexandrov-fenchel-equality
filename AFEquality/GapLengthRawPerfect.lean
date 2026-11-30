/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawAdapted
import AFEquality.RulingPlaneVariation
import Mathlib.Topology.Perfect

/-! Relative perfection of the intrinsic extreme trace on the open
signed-arclength interval of any entry ruling. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter RuledQuadric
open scoped Topology

theorem GapNullBall.perfect_ruling_trace {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x∈ball a R) (ex : extremeOn Ω F x) (j : Fin 3) (v : Sphere 3)
    (dir : v.val∈gapFlatSpace Ω (F j) x) {r : ℝ} (room : r≤R-dist x a) :
    Perfect {t : Ioo (-r) r | extremeOn Ω F (x+t.val • v.val)} := by
  let X (s : ℝ) := x+s • v.val
  let T := {s : ℝ | extremeOn Ω F (X s)}
  have distX (s t : ℝ) : dist (X s) (X t)=|s-t| := by
    rw [dist_eq_norm,show X s-X t=(s-t) • v.val by dsimp [X]; module,norm_smul,Real.norm_eq_abs,
      mem_sphere_zero_iff_norm.mp v.property,mul_one]
  have step (t : ℝ) : dist (X t) x=|t| := by simpa [X] using distX t 0
  have nz : v.val≠0 := fun h => by simpa [h] using mem_sphere_zero_iff_norm.mp v.property
  constructor
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro t outside
    have atT := abs_lt.mpr t.property
    let q := (|t.val|+r)/2
    have tq : |t.val|<q := by dsimp [q]; linarith
    have qr : q<r := by dsimp [q]; linarith
    have closed : IsClosed (Icc (-q) q ∩ T) :=
      S.closed_trace hx ex j dir nz isClosed_Icc (fun s hs => (step s).symm ▸ ((abs_le.mpr hs).trans_lt qr).trans_le room)
    have off : t∈(Subtype.val ⁻¹' (Icc (-q) q ∩ T))ᶜ := fun h => outside h.2
    have inside : t∈Subtype.val ⁻¹' Ioo (-q) q := abs_lt.mp tq
    filter_upwards [(closed.preimage continuous_subtype_val).isOpen_compl.mem_nhds off,
      (isOpen_Ioo.preimage continuous_subtype_val).mem_nhds inside] with s hs si
    exact fun e => hs ⟨⟨si.1.le,si.2.le⟩,e⟩
  · apply preperfect_iff_nhds.mpr
    intro t et U ht
    obtain ⟨δ,dp,near⟩ := Metric.mem_nhds_iff.mp ht
    have atT := abs_lt.mpr t.property
    have reach : dist (X t.val) x<R-dist x a := (step t.val).symm ▸ atT.trans_le room
    have ti : X t.val∈ball a R := (dist_triangle _ x a).trans_lt (by linarith)
    have onLine : X t.val∈gapRuling Ω (F j) x := AffineSubspace.mem_mk'.mpr
      (by simpa [X] using (gapFlatSpace Ω (F j) x).smul_mem t.val dir)
    have same := S.ruling_at hx ex j onLine reach
    obtain ⟨z,⟨⟨ez,line⟩,different⟩,close⟩ := Metric.mem_closure_iff.mp (S.ruling_accumulation ti et j)
      (min δ (r-|t.val|)) (lt_min dp (sub_pos.mpr atT))
    rw [same] at line
    have member : z-x∈gapFlatSpace Ω (F j) x := AffineSubspace.mem_mk'.mp line
    rw [← gap_unit_span (S.flat_chord hx ex j).1 dir] at member
    obtain ⟨s,eq⟩ := Submodule.mem_span_singleton.mp member
    have pos : X s=z := by dsimp [X]; rw [eq]; abel
    rw [← pos,dist_comm,distX] at close
    have st : |s-t.val|<r-|t.val| := close.trans_le (min_le_right ..)
    have sr : |s|<r := by
      have b := abs_add_le (s-t.val) t.val
      rw [sub_add_cancel] at b
      linarith
    let u : Ioo (-r) r := ⟨s,abs_lt.mp sr⟩
    have ut : u∈ball t δ := show dist s t.val<δ from Real.dist_eq s t.val ▸ close.trans_le (min_le_left ..)
    refine ⟨u,⟨near ut,show extremeOn Ω F (X s) from pos.symm ▸ ez⟩,?_⟩
    intro e
    exact different (mem_singleton_iff.mpr (pos.symm.trans (congrArg X (congrArg Subtype.val e))))

end AFEquality.Parabolic
