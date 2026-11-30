/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapDoubleRibbonTransfer
import AFEquality.PlaneFluxRaw

/-! Two transverse-plane applications of the planar flux theorem rule out a
locally constant tangent plane even when the two partner rulings coincide. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module RuledQuadric

private theorem line_le {U V : Submodule ℝ (Space 3)} (r : finrank ℝ U=1) {v : Space 3}
    (nz : v≠0) (hu : v∈U) (hv : v∈V) : U≤V := by
  have e : ℝ ∙ v=U := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr hu)
    (by rw [r,finrank_span_singleton nz])
  exact e ▸ (Submodule.span_singleton_le_iff_mem ..).mpr hv

theorem GapNullBall.varying_plane_of_aligned_sweep {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x∈ball a R) (ex : extremeOn Ω F x) (σ : Equiv.Perm (Fin 3))
    (same : gapFlatSpace Ω (F (σ 1)) x=gapFlatSpace Ω (F (σ 2)) x)
    (diff : gapFlatSpace Ω (F (σ 1)) x≠gapFlatSpace Ω (F (σ 0)) x)
    (fill : ∀ j k : Fin 3, gapFlatSpace Ω (F j) x ≠ gapFlatSpace Ω (F k) x →
      ∀ H : Submodule ℝ (Space 3), H=gapFlatSpace Ω (F j) x ⊔ gapFlatSpace Ω (F k) x →
        (∃ r>0, ∀ y∈ball x r, y∈gapRuling Ω (F j) x → gapFlatSpace Ω (F k) y≤H) →
        ∃ δ>0, ∀ y∈ball x δ, y-x∈H → gapFlatSpace Ω (F k) y≤H)
    (δ : ℝ) (dp : 0<δ) :
    ∃ w ∈ ball x δ, w∈gapRuling Ω (F (σ 1)) x ∧ extremeOn Ω F w ∧
      gapTangentPlane Ω F (σ 1) (σ 0) w ≠ gapTangentPlane Ω F (σ 1) (σ 0) x := by
  let U := fun (j : Fin 3) (y : Space 3) => gapFlatSpace Ω (F (σ j)) y
  let H := U 1 x ⊔ U 0 x
  have r (j : Fin 3) : finrank ℝ (U j x)=1 := (S.flat_chord hx ex (σ j)).1
  have h2 : finrank ℝ H=2 := by
    apply (two_lines_fill_plane (r 1) (r 0) diff (V:=H) _ le_sup_left le_sup_right).2
    have d := Submodule.finrank_sup_add_finrank_inf_eq (U 1 x) (U 0 x)
    change finrank ℝ (U 1 x ⊔ U 0 x : Submodule ℝ (Space 3)) ≤ 2
    rw [r,r] at d; omega
  have room : 0<R-dist x a := sub_pos.mpr hx
  by_contra absent
  let e := min δ ((R-dist x a)/3)
  have ep : 0<e := lt_min dp (by linarith)
  have fits : 2*e≤R-dist x a := by dsimp [e]; linarith [min_le_right δ ((R-dist x a)/3)]
  have align (b : Space 3) (bh : b∈ball x e) (line : b∈gapRuling Ω (F (σ 1)) x) (eb : extremeOn Ω F b) : U 0 b≤H := by
    have keep : gapTangentPlane Ω F (σ 1) (σ 0) b=gapTangentPlane Ω F (σ 1) (σ 0) x := by
      by_contra ne
      exact absent ⟨b,(mem_ball.mp bh).trans_le (min_le_left ..),line,eb,ne⟩
    have ds := congrArg AffineSubspace.direction keep
    have v : U 1 b ⊔ U 0 b=H := by simpa only [gapTangentPlane,AffineSubspace.direction_mk'] using ds
    exact v ▸ le_sup_right
  obtain ⟨ρ,pp,disk⟩ := fill (σ 1) (σ 0) diff H rfl ⟨e,ep,
    S.alignment_on_chord hx ex (σ 1) (σ 0) diff H le_sup_left ep fits align⟩
  let q := min ρ ((R-dist x a)/3)
  have qp : 0<q := lt_min pp (by linarith)
  have small : 2*q≤R-dist x a := by dsimp [q]; linarith [min_le_right ρ ((R-dist x a)/3)]
  let τ := (Equiv.swap (0:Fin 3) 1).trans σ
  have at0 : τ 0=σ 1 := by simp [τ]
  have at1 : τ 1=σ 0 := by simp [τ]
  have at2 : τ 2=σ 2 := by simp [τ,Equiv.swap_apply_of_ne_of_ne (by decide : (2:Fin 3)≠0) (by decide : (2:Fin 3)≠1)]
  have partners (y : Space 3) (bq : y∈ball x q) (line : y∈gapRuling Ω (F (σ 0)) x) (ey : extremeOn Ω F y) :
      U 1 y≤H := by
    by_contra nle
    have distq : dist y x<q := bq
    have yb : y∈ball a R := (dist_triangle y x a).trans_lt (by linarith)
    have yr : dist y x<ρ := distq.trans_le (min_le_left ..)
    have yh : y-x∈H := (show U 0 x≤H from le_sup_right) (AffineSubspace.mem_mk'.mp line)
    apply S.exclude_tangential_plane_of_transverse yb ey τ H h2
    · intro v vh vu _
      rw [at0] at vu
      by_contra nz
      exact nle (line_le (S.flat_chord yb ey (σ 1)).1 nz vu vh)
    · refine ⟨ρ-dist y x,sub_pos.mpr yr,?_⟩
      intro z hzy plane
      rw [at1]
      apply disk z ((dist_triangle z y x).trans_lt (by linarith [mem_ball.mp hzy]))
      rw [show z-x=(z-y)+(y-x) by abel]
      exact H.add_mem plane yh
  have second := fill (σ 0) (σ 1) (Ne.symm diff) H (sup_comm ..) ⟨q,qp,
    S.alignment_on_chord hx ex (σ 0) (σ 1) (Ne.symm diff) H le_sup_right qp small partners⟩
  apply S.exclude_tangential_plane_of_transverse hx ex σ H h2 _ second
  intro v _ v0 v2
  by_contra nz
  have v1 : v∈U 1 x := by change v∈gapFlatSpace Ω (F (σ 1)) x; rw [same]; exact v2
  exact diff (le_antisymm (line_le (r 1) nz v1 v0) (line_le (r 0) nz v0 v1))

end AFEquality.Parabolic
