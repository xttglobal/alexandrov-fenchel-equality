/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.IndependentGapPagesNeighborhood
import AFEquality.GapLengthRawStrip

/-! The pencil of planes through the standing ruling, in the independent
frame of a marked extreme. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module RuledQuadric
open scoped Topology

def rulingPageForm (B : Basis (Fin 3) ℝ (Space 3)) (q : ℝ) := B.coord 0-q • B.coord 2
def rulingPageSlope (B : Basis (Fin 3) ℝ (Space 3)) (v : Space 3) := B.coord 0 v/B.coord 2 v

theorem rulingPageSlope_facing (B : Basis (Fin 3) ℝ (Space 3)) (T : Submodule ℝ (Space 3)) (w : Space 3) :
    rulingPageSlope B (gapFacing T w)=rulingPageSlope B (gapUnit T).val := by
  simp only [gapFacing]
  split <;> simp [rulingPageSlope]

theorem GapNullBall.pageSlope_continuous {Ω F a R} (S : GapNullBall Ω F a R) {y : Space 3}
    (yb : y∈ball a R) (ey : extremeOn Ω F y) (j : Fin 3) (B : Basis (Fin 3) ℝ (Space 3))
    {w : Space 3} (wu : ‖w‖=1) (wd : w∈gapFlatSpace Ω (F j) y) (den : B.coord 2 w≠0) :
    ContinuousWithinAt (fun z => rulingPageSlope B (gapUnit (gapFlatSpace Ω (F j) z)).val)
      {z | extremeOn Ω F z} y := by
  have t := S.facing_tendsto yb ey wu wd
  have cv (i : Fin 3) := ((B.coord i).continuous_of_finiteDimensional.tendsto w).comp t
  have lim := (cv 0).div (cv 2) den
  have e : rulingPageSlope B w=rulingPageSlope B (gapUnit (gapFlatSpace Ω (F j) y)).val := by
    rcases gap_unit_choices (S.flat_chord yb ey j).1 wu (mem_sphere_zero_iff_norm.mp (gapUnit _).property) wd
      (gapUnit_mem (S.flat_chord yb ey j).1) with h|h <;> rw [h] <;> simp [rulingPageSlope]
  rw [ContinuousWithinAt]
  rw [← e]
  exact lim.congr (fun z => rulingPageSlope_facing B _ _)

theorem rulingPageForm_injective (B : Basis (Fin 3) ℝ (Space 3)) :
    Function.Injective (fun q => LinearMap.ker (rulingPageForm B q)) := by
  intro p q eq
  let v := p • B 0+B 2
  have a : v∈LinearMap.ker (rulingPageForm B p) := by simp [v,rulingPageForm,LinearMap.mem_ker,Basis.coord_apply,Basis.repr_self_apply]
  change LinearMap.ker (rulingPageForm B p)=LinearMap.ker (rulingPageForm B q) at eq
  rw [eq,LinearMap.mem_ker] at a
  simpa [v,rulingPageForm,Basis.coord_apply,Basis.repr_self_apply,sub_eq_zero] using a

theorem GapNullBall.ruling_page_equation {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x∈ball a R) (ex : extremeOn Ω F x) {σ : Equiv.Perm (Fin 3)} (A : IndependentRulingFrame Ω F σ x)
    {s : ℝ} {y : Space 3} (atY : y=x+s • A.basis 1) (near : dist y x<R-dist x a) (ey : extremeOn Ω F y)
    {v : Space 3} (vu : ‖v‖=1) (vd : v∈gapFlatSpace Ω (F (σ 2)) y) (den : A.basis.coord 2 v≠0) :
    gapTangentPlane Ω F (σ 1) (σ 2) y = AffineSubspace.mk' x (LinearMap.ker (rulingPageForm A.basis (rulingPageSlope A.basis v))) := by
  let B := A.basis
  let q := rulingPageSlope B v
  let f := rulingPageForm B q
  have yR : y∈ball a R := (dist_triangle y x a).trans_lt (by linarith)
  have line : y∈gapRuling Ω (F (σ 1)) x := by
    rw [atY]; apply AffineSubspace.mem_mk'.mpr
    simpa using (gapFlatSpace Ω (F (σ 1)) x).smul_mem s (A.flat 1)
  have eq := ((S.flat_chord hx ex (σ 1)).2.choose_spec _ line near).1
  have span {y : Space 3} (yb : y∈ball a R) (e : extremeOn Ω F y) {z : Space 3} {j : Fin 3}
      (unit : ‖z‖=1) (flat : z∈gapFlatSpace Ω (F j) y) : ℝ ∙ z=gapFlatSpace Ω (F j) y :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr flat)
      (by rw [(S.flat_chord yb e j).1,finrank_span_singleton (norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero))])
  have first : ℝ ∙ B 1=gapFlatSpace Ω (F (σ 1)) y := (span hx ex (A.unit 1) (A.flat 1)).trans eq.symm
  have second := span yR ey vu vd
  have ub : B 1∈LinearMap.ker f := by simp [f,rulingPageForm,LinearMap.mem_ker,Basis.coord_apply,Basis.repr_self_apply]
  have wp : v∈LinearMap.ker f := by
    change B.coord 0 v - B.coord 0 v/B.coord 2 v * B.coord 2 v = 0
    rw [div_mul_cancel₀ _ den,sub_self]
  have fnz : f≠0 := by
    intro z
    have h := congrArg (fun g : Space 3 →ₗ[ℝ] ℝ => g (B 0)) z
    simpa [f,rulingPageForm,Basis.coord_apply,Basis.repr_self_apply] using h
  have dim : finrank ℝ (LinearMap.ker f)=2 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero fnz
    simp only [finrank_euclideanSpace, Fintype.card_fin] at h
    omega
  have diff : gapFlatSpace Ω (F (σ 1)) y≠gapFlatSpace Ω (F (σ 2)) y := by
    intro e
    have vline : v∈ℝ ∙ B 1 := first.symm ▸ e.symm ▸ vd
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp vline
    exact den (by simp [B,Basis.coord_apply,Basis.repr_self_apply])
  have full := (two_lines_fill_plane (S.flat_chord yR ey _).1 (S.flat_chord yR ey _).1 diff dim.le
    (first ▸ (Submodule.span_singleton_le_iff_mem ..).mpr ub) (second ▸ (Submodule.span_singleton_le_iff_mem ..).mpr wp)).1
  have ym : y∈AffineSubspace.mk' x (LinearMap.ker f) := by
    rw [atY]; apply AffineSubspace.mem_mk'.mpr
    simpa using (LinearMap.ker f).smul_mem s ub
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (AffineSubspace.self_mem_mk' y _) ym).mpr
  simpa only [AffineSubspace.direction_mk'] using full

end AFEquality.Parabolic

