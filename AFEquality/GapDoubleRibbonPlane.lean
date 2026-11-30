/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapDoubleRibbon

/-! The affine-plane formulation of the tangent-plane variation along a double ruling. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module RuledQuadric

/-- No single affine plane contains the odd partner's flats all along a neighborhood on the double ruling. -/
theorem GapNullBall.no_plane_of_varying_ruling {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x∈ball a R) (ex : extremeOn Ω F x) (σ : Equiv.Perm (Fin 3))
    (diff : gapFlatSpace Ω (F (σ 1)) x≠gapFlatSpace Ω (F (σ 0)) x)
    (varying : ∀ ε>0, ∃ w ∈ ball x ε, w∈gapRuling Ω (F (σ 1)) x ∧ extremeOn Ω F w ∧
      gapTangentPlane Ω F (σ 1) (σ 0) w ≠ gapTangentPlane Ω F (σ 1) (σ 0) x)
    (A : AffineSubspace ℝ (Space 3)) (rank : finrank ℝ A.direction=2) {r : ℝ} (pr : 0<r) :
    ¬∀ y∈ball x r, y∈gapRuling Ω (F (σ 1)) x → gapRuling Ω (F (σ 0)) y≤A := by
  intro along
  let U := fun j : Fin 3 => gapFlatSpace Ω (F (σ j)) x
  have ur : finrank ℝ (U 1)=1 := (S.flat_chord hx ex (σ 1)).1
  have xbase : x∈gapRuling Ω (F (σ 1)) x := AffineSubspace.self_mem_mk' _ _
  have inside (y : Space 3) (yb : y∈ball x r) (ys : y∈gapRuling Ω (F (σ 1)) x) : y∈A :=
    along y yb ys (AffineSubspace.self_mem_mk' _ _)
  have xA := inside x (mem_ball_self pr) xbase
  letI : Nontrivial (U 1) := nontrivial_of_finrank_pos (R:=ℝ) (by omega)
  obtain ⟨v,hv⟩ := exists_norm_eq (U 1) (half_pos pr).le
  have norm : ‖(v:Space 3)‖=r/2 := hv
  have vn : (v:Space 3)≠0 := by intro eq; rw [eq,norm_zero] at norm; linarith
  have ya := inside (x+v.val) (by rw [mem_ball_iff_norm,add_sub_cancel_left,norm]; linarith)
    (AffineSubspace.mem_mk'.mpr (by simpa using v.property))
  have dv : (v:Space 3)∈A.direction := by simpa using AffineSubspace.vsub_mem_direction ya xA
  have span : ℝ ∙ v.val=U 1 := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr v.property)
    (by rw [ur,finrank_span_singleton vn])
  have Uin : U 1≤A.direction := span ▸ (Submodule.span_singleton_le_iff_mem ..).mpr dv
  let e := min r ((R-dist x a)/3)
  have room : 0<R-dist x a := sub_pos.mpr hx
  have ep : 0<e := lt_min pr (by linarith)
  obtain ⟨w,wNear,ws,ew,vary⟩ := varying e ep
  have eq (z : Space 3) (zn : z∈ball x e) (zs : z∈gapRuling Ω (F (σ 1)) x) (ez : extremeOn Ω F z) :
      gapTangentPlane Ω F (σ 1) (σ 0) z=A := by
    have dz : dist z x < (R-dist x a)/3 := (mem_ball.mp zn).trans_le (min_le_right ..)
    have roomZ : dist z x < R-dist x a := by linarith
    have zb : z∈ball a R := (dist_triangle z x a).trans_lt (by linarith)
    have two := S.mixed_rulings_distinct zb ez (σ 1) (σ 0) diff (by rw [dist_comm]; linarith [dist_triangle z x a])
    have odd := along z ((mem_ball.mp zn).trans_le (min_le_left ..)) zs
    have Ueq := (S.flat_chord hx ex (σ 1)).2.choose_spec z zs roomZ |>.1
    have od : gapFlatSpace Ω (F (σ 0)) z≤A.direction := by simpa only [gapRuling,AffineSubspace.direction_mk'] using AffineSubspace.direction_le odd
    have d : gapFlatSpace Ω (F (σ 1)) z ≠ gapFlatSpace Ω (F (σ 0)) z := by
      intro he; apply two
      exact (S.ruling_at hx ex (σ 1) zs roomZ).symm.trans (congrArg (AffineSubspace.mk' z) he)
    have ranks := two_lines_fill_plane (S.flat_chord zb ez (σ 1)).1 (S.flat_chord zb ez (σ 0)).1 d rank.le (Ueq.symm ▸ Uin) od
    exact (AffineSubspace.eq_iff_direction_eq_of_mem (AffineSubspace.self_mem_mk' z _) (odd (AffineSubspace.self_mem_mk' _ _))).mpr
      (by simpa only [gapTangentPlane,AffineSubspace.direction_mk'] using ranks.1)
  exact vary ((eq w wNear ws ew).trans (eq x (mem_ball_self ep) xbase ex).symm)

/-- The odd partner flat cannot remain in a fixed affine plane on any neighborhood in the double ruling. -/
theorem GapNullBall.no_plane_on_double_ruling {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x∈ball a R) (ex : extremeOn Ω F x) (σ : Equiv.Perm (Fin 3))
    (same : gapFlatSpace Ω (F (σ 1)) x=gapFlatSpace Ω (F (σ 2)) x)
    (diff : gapFlatSpace Ω (F (σ 1)) x≠gapFlatSpace Ω (F (σ 0)) x)
    (A : AffineSubspace ℝ (Space 3)) (rank : finrank ℝ A.direction=2) {r : ℝ} (pr : 0<r) :
    ¬∀ y∈ball x r, y∈gapRuling Ω (F (σ 1)) x → gapRuling Ω (F (σ 0)) y≤A :=
  S.no_plane_of_varying_ruling hx ex σ diff (S.double_ruling_varying_plane hx ex σ same diff) A rank pr

end AFEquality.Parabolic
