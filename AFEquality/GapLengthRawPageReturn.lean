/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawGraphs

/-! An extreme return and the absence of earlier returns in page
coordinates construct the two-sided gap. The full common-plane and
strip-incidence input to the page builder follows for the first return
in either family. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module RuledQuadric

theorem GapRulingWindow.page_return_incidence {Ω F a R} {S : GapNullBall Ω F a R} (W : GapRulingWindow S)
    {j k : Fin 3} (kinds : (j=W.permutation 0 ∧ k=W.permutation 1) ∨ (j=W.permutation 1 ∧ k=W.permutation 0))
    {K : Set (Space 3)} (sub : K ⊆ ball a W.radius) (cv : Convex ℝ K) (N : Set (Space 3))
    (graphable : ∀ x ∈ gapGraphExtremes K Ω F j ∩ N, (gapUnit (gapFlatSpace Ω (F k) x)).val 0 ≠ 0)
    (z : ℝ) (hp : xyz z 0 0 ∈ gapGraphExtremes K Ω F j)
    (horizontal : (gapRuling Ω (F k) (xyz z 0 0) : Set (Space 3)) = range (fun s : ℝ => xyz s 0 0))
    (y : ℝ) (positive : 0<y)
    (far : (gapGraphPartner Ω (F j) (xyz z 0 0)).point y ∈ gapGraphExtremes K Ω F j)
    (gap : ∀ t ∈ Ioo 0 y, (gapGraphPartner Ω (F j) (xyz z 0 0)).point t ∉ gapGraphExtremes K Ω F j) :
    let D (w : Space 3) := (gapUnit (gapFlatSpace Ω (F k) w)).val
    let B := gapGraphPartner Ω (F j)
    TwoSidedGapIncidence (gapGraphExtremes K Ω F j) N B (fun w => (gapRuling Ω (F k) w : Set (Space 3)))
      (gapTangentPlane Ω F j k) (fun w => D w 1 / D w 0) (fun w => D w 2 / D w 0)
      z W.edgeRadius ((B (xyz z 0 0)).point y) := by
  intro D B
  let p := xyz z 0 0
  let L := B p
  let v := gapGraphDirection L
  let d := (y/2) • v
  let m := p+d
  have base : L.point 0=p := by simpa [L,B,p] using gapGraph_through Ω (F j) p
  have param (s : ℝ) : L.point s=p+s • v := by rw [L.point_eq,base]
  have minus : m-d=p := add_sub_cancel_right .. 
  have plus : m+d=L.point y := by rw [param]; dsimp only [m,d]; module
  have pIn : p ∈ ball a W.radius := sub hp.1
  have qIn : L.point y ∈ ball a W.radius := sub far.1
  let E := gapGraphExtremes K Ω F j
  have graphs (x) (hx : x ∈ E) : range (B x).point=(gapRuling Ω (F j) x : Set (Space 3)) :=
    S.graph_range (W.inside (sub hx.1)) hx.2.1 hx.2.2
  have onLine (s : ℝ) : L.point s ∈ gapRuling Ω (F j) p := (Set.ext_iff.mp (graphs _ hp) _).mp (mem_range_self s)
  have dn : d ≠ 0 := by
    intro zero
    have h := congrArg (fun z : Space 3 => z 1) zero
    have eq : y/2=0 := by simpa [d,v,gapGraphDirection,PiLp.smul_apply] using h
    linarith
  have dm : d ∈ gapFlatSpace Ω (F j) p := by
    have h := AffineSubspace.mem_mk'.mp (onLine (y/2))
    simpa only [param,vsub_eq_sub,add_sub_cancel_left] using h
  have noext (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : ¬extremeOn Ω F (m+t • d) := by
    let c := (1+t)/2
    have c0 : 0<c := by dsimp [c]; linarith [ht.1]
    have c1 : c<1 := by dsimp [c]; linarith [ht.2]
    have between : c*y ∈ Ioo 0 y := ⟨mul_pos c0 positive,by simpa using mul_lt_mul_of_pos_right c1 positive⟩
    have expr : m+t • d=L.point (c*y) := by rw [param]; dsimp only [c,m,d]; module
    have mid : L.point (c*y) ∈ K := by
      have mem := cv hp.1 far.1 (sub_nonneg.mpr c1.le) c0.le (sub_add_cancel 1 c)
      convert mem using 1
      rw [param,param]
      module
    intro ex
    exact gap _ between (W.graph_patch_on_line sub hp (onLine _) mid (expr ▸ ex))
  have segment := W.gap_segment kinds dn (minus.symm ▸ pIn) (plus.symm ▸ qIn)
    (minus.symm ▸ hp.2.1) (plus.symm ▸ far.2.1) (minus.symm ▸ dm) noext
  have axial (w : Space 3) (hw : w ∈ E ∩ N) (s : ℝ) :
      gapAxialPoint (fun u => D u 1/D u 0) (fun u => D u 2/D u 0) w s ∈ gapRuling Ω (F k) w := by
    rw [gapAxialPoint_of_direction D w (graphable w hw)]
    apply AffineSubspace.mem_mk'.mpr
    simpa using (gapFlatSpace Ω (F k) w).smul_mem ((s-w 0)/D w 0)
      (gapUnit_mem (S.flat_chord (W.inside (sub hw.1.1)) hw.1.2.1 k).1)
  have inc := W.page_strip segment minus (minus.symm ▸ pIn) (plus.symm ▸ qIn) E N B _ _
    (fun x e => ⟨sub e.1,e.2.1⟩) graphs axial (minus.symm ▸ hp) (plus.symm ▸ far) horizontal
  exact plus ▸ inc

end AFEquality.Parabolic
