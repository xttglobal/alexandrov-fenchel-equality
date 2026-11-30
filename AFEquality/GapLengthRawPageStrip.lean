/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawProjection

/-! The Cartesian strip-incidence argument of the gap-length hypothesis
from a gap and the two ruling graphs in its page frame. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module RuledQuadric

theorem gapTangentPlane_span (Ω : Set (Space 3)) (F : Fin 3 → Space 3 → ℝ) (j k : Fin 3) (x : Space 3) :
    gapTangentPlane Ω F j k x = affineSpan ℝ
      ((gapRuling Ω (F j) x : Set (Space 3)) ∪ (gapRuling Ω (F k) x : Set (Space 3))) := by
  let A := gapRuling Ω (F j) x
  let B := gapRuling Ω (F k) x
  have ha : x ∈ A := AffineSubspace.self_mem_mk' x _
  have hb : x ∈ B := AffineSubspace.self_mem_mk' x _
  rw [AffineSubspace.span_union,AffineSubspace.affineSpan_coe,AffineSubspace.affineSpan_coe]
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (AffineSubspace.self_mem_mk' x _)
    ((show A ≤ A ⊔ B from le_sup_left) ha)).mpr
  rw [AffineSubspace.direction_sup ha hb]
  simp only [A,B,gapRuling,gapTangentPlane,AffineSubspace.direction_mk',vsub_self,
    Submodule.span_zero_singleton,sup_bot_eq]

private def equationPlane (θ : ℝ) : AffineSubspace ℝ (Space 3) where
  carrier := {w | w 2=θ*w 1}
  smul_vsub_vadd_mem' t u v w hu hv hw := by
    change (t • (u-v)+w) 2=θ*(t • (u-v)+w) 1
    change u 2=θ*u 1 at hu
    change v 2=θ*v 1 at hv
    change w 2=θ*w 1 at hw
    simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,hu,hv,hw]
    ring

theorem gapTangentPlane_graph_equation {Ω F} {j k : Fin 3} (z : ℝ) (L : GapPartnerLine)
    (axis : (gapRuling Ω (F k) (xyz z 0 0) : Set (Space 3)) = range (fun s : ℝ => xyz s 0 0))
    (graph : (gapRuling Ω (F j) (xyz z 0 0) : Set (Space 3)) = range L.point) :
    ∀ w, w ∈ gapTangentPlane Ω F j k (xyz z 0 0) ↔ w 2=L.heightSlope*w 1 := by
  let P := gapTangentPlane Ω F j k (xyz z 0 0)
  have sp : P=affineSpan ℝ (range L.point ∪ range (fun s : ℝ => xyz s 0 0)) := by
    dsimp only [P]
    rw [gapTangentPlane_span,axis,graph]
  have axial (s : ℝ) : xyz s 0 0 ∈ P := sp.symm ▸ subset_affineSpan ℝ _ (Or.inr (mem_range_self _))
  have partner (s : ℝ) : L.point s ∈ P := sp.symm ▸ subset_affineSpan ℝ _ (Or.inl (mem_range_self _))
  have base : xyz z 0 0 ∈ range L.point := graph ▸ AffineSubspace.self_mem_mk' _ _
  obtain ⟨t,eq⟩ := base
  have t0 : t=0 := by simpa [GapPartnerLine.point] using congrArg (fun w : Space 3 => w 1) eq
  have h0 : L.heightIntercept=0 := by
    simpa [t0,GapPartnerLine.point,GapPartnerLine.heightAt] using congrArg (fun w : Space 3 => w 2) eq
  have upper : P ≤ equationPlane L.heightSlope := by
    rw [sp,affineSpan_le]
    rintro w (⟨s,rfl⟩|⟨s,rfl⟩)
    · change (L.point s) 2 = _*(L.point s) 1
      simp [GapPartnerLine.point,GapPartnerLine.heightAt,h0,mul_comm]
    · change (xyz s 0 0) 2 = _*(xyz s 0 0) 1
      simp
  refine fun w => ⟨fun h => upper h,fun hw => ?_⟩
  have reach := P.smul_vsub_vadd_mem (1 : ℝ) (axial (w 0-L.axis (w 1))) (axial 0) (partner (w 1))
  have rep : (1 : ℝ) • (xyz (w 0-L.axis (w 1)) 0 0-xyz 0 0 0)+L.point (w 1)=w := by
    ext n
    fin_cases n <;> simp [GapPartnerLine.point,GapPartnerLine.heightAt,h0,PiLp.add_apply,PiLp.sub_apply,hw,mul_comm]
  exact rep ▸ reach

/-- The common plane at the gap ends and the strip incidence supply the
incidence hypothesis of `GapLengthLines.page_of_gap_incidence` for either
ordering of the two ruling families. All geometry below is in the Euclidean
page frame. -/
theorem GapRulingWindow.page_strip {Ω F a R} {S : GapNullBall Ω F a R} (W : GapRulingWindow S)
    {j k m d} (G : GapNullBallSegment S j k m d W.edgeRadius) {z : ℝ}
    (anchor : m-d = xyz z 0 0) (left : m-d ∈ ball a W.radius) (right : m+d ∈ ball a W.radius)
    (E N : Set (Space 3)) (B : Space 3 → GapPartnerLine) (α β : Space 3 → ℝ)
    (anchors : ∀ x ∈ E, x ∈ ball a W.radius ∧ extremeOn Ω F x)
    (graph : ∀ x ∈ E, range (B x).point=(gapRuling Ω (F j) x : Set (Space 3)))
    (axial : ∀ x ∈ E ∩ N, ∀ s, gapAxialPoint α β x s ∈ gapRuling Ω (F k) x)
    (near : m-d ∈ E) (far : m+d ∈ E)
    (horizontal : (gapRuling Ω (F k) (xyz z 0 0) : Set (Space 3)) = range (fun s : ℝ => xyz s 0 0)) :
    TwoSidedGapIncidence E N B (fun w => (gapRuling Ω (F k) w : Set (Space 3)))
      (gapTangentPlane Ω F j k) α β z W.edgeRadius (m+d) := by
  let H := gapEdgeHull Ω (F k) (m-d) (m+d) W.edgeRadius
  have atAnchor : xyz z 0 0 ∈ E := anchor ▸ near
  have eqn := gapTangentPlane_graph_equation z (B (xyz z 0 0)) horizontal (graph _ atAnchor).symm
  have leftEq (w : Space 3) : w ∈ gapTangentPlane Ω F j k (m-d) ↔ w 2=gapTraceSlope B z*w 1 := anchor.symm ▸ eqn w
  have common := G.common_plane_contact.1
  have inHull (s x : ℝ) (mem : (s,x) ∈ interior (gapStripHull
      (fun w => (gapRuling Ω (F k) w : Set (Space 3))) z W.edgeRadius (m+d))) :
      xyz s x (gapTraceSlope B z*x) ∈ intrinsicInterior ℝ H := by
    apply gap_projected_interior (fun w => G.hull_plane.symm ▸ leftEq w)
    simpa only [H,anchor,gap_project_edgeHull (m+d) horizontal] using mem
  have rightOn : m+d ∈ gapRuling Ω (F j) (m-d) := by
    apply AffineSubspace.mem_mk'.mpr
    change (m+d)-(m-d) ∈ _
    rw [show (m+d)-(m-d)=(2 : ℝ) • d by module]
    exact (gapFlatSpace Ω (F j) (m-d)).smul_mem 2 G.axis
  refine ⟨gapPartnerLine_eq_of_range ?_,fun w => common ▸ leftEq w,?_,?_⟩
  · rw [graph _ far,graph _ atAnchor,← anchor]
    exact congrArg (fun L : AffineSubspace ℝ (Space 3) => (L : Set (Space 3)))
      (S.ruling_at G.left_ball G.left_extreme j rightOn (W.within_chord left right))
  · rintro L ⟨p,hp,rfl⟩ x mem height
    let L := B p
    have h : L.point x ∈ intrinsicInterior ℝ H := by
      simpa only [L,GapPartnerLine.point,height] using inHull _ _ mem
    have rule := (W.strip_incidences G left right h).2 p (anchors p hp).1 (anchors p hp).2
    have line (s : ℝ) : L.point s ∈ gapRuling Ω (F j) p := by
      change L.point s ∈ (gapRuling Ω (F j) p : Set (Space 3))
      rw [← graph p hp]; exact mem_range_self s
    have whole := rule.2 (line x)
    have eq (s : ℝ) := (leftEq _).mp (whole (line s))
    have zero := eq 0
    have one := eq 1
    simp only [L,GapPartnerLine.point,GapPartnerLine.heightAt,xyz_third,xyz_second,
      zero_mul,one_mul,mul_zero,mul_one,add_zero] at zero one
    linarith
  · intro p hp s x mem eq
    have h := inHull _ _ mem
    have out := ((W.strip_incidences G left right h).2 p (anchors p hp.1).1 (anchors p hp.1).2).1
    exact out (eq ▸ axial p hp s)

end AFEquality.Parabolic
