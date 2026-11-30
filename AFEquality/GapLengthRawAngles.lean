/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawSlopes
import AFEquality.NormalFormQuadricGerms

/-! Uniform control of coordinates in all page frames about a marked
extreme point. The test for the transverse coordinate does not choose
a sign for either ruling field. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module RuledQuadric
open scoped Topology RealInnerProductSpace

theorem GapNullBall.joint_direction_neighborhood {Ω F a R} (S : GapNullBall Ω F a R) {b : Space 3}
    (hb : b ∈ ball a R) (ex : extremeOn Ω F b) {n : ℕ} (j : Fin n → Fin 3)
    {O : Set (Fin n → Sphere 3)} (op : IsOpen O)
    (base : ∀ u : Fin n → Sphere 3, (∀ t, (u t).val ∈ gapFlatSpace Ω (F (j t)) b) → u ∈ O) :
    ∃ ρ>0, ∀ (x : Fin n → Space 3) (u : Fin n → Sphere 3),
      (∀ t, x t ∈ ball b ρ ∧ extremeOn Ω F (x t) ∧ (u t).val ∈ gapFlatSpace Ω (F (j t)) (x t)) → u ∈ O := by
  by_contra! bad
  let δ (n : ℕ) := 1/((n : ℝ)+1)
  have dp (n) : 0<δ n := by dsimp [δ]; positivity
  choose X U data fail using fun n => bad (δ n) (dp n)
  obtain ⟨u,_,l,mono,cv⟩ := (isCompact_univ : IsCompact (univ : Set (Fin n → Sphere 3))).tendsto_subseq
    (fun m => mem_univ (U m))
  have ux (i : Fin n) : Tendsto (fun m => X m i) atTop (𝓝 b) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    have lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [(tendsto_order.mp lim).2 ε ep] with m hm
    exact (mem_ball.mp (data m i).1).trans hm
  have member (i : Fin n) := flat_of_converging_units S hb ex (j i) ((ux i).comp mono.tendsto_atTop)
    (tendsto_pi_nhds.mp cv i) (fun n => (data (l n) i).2.1) (fun n => (data (l n) i).2.2)
  have eventuallyGood : ∀ᶠ m in atTop, U (l m) ∈ O := cv (op.mem_nhds (base u member))
  obtain ⟨m,hm⟩ := eventuallyGood.exists
  exact fail (l m) hm

private theorem unit_multiple {T : Submodule ℝ (Space 3)} (rank : finrank ℝ T=1)
    {v u : Sphere 3} (hv : v.val ∈ T) (hu : u.val ∈ T) :
    ∃ t : ℝ, |t|=1 ∧ u.val=t • v.val := by
  have nz : v.val ≠ 0 := fun e => by simpa [e] using mem_sphere_zero_iff_norm.mp v.property
  have span : ℝ ∙ v.val=T := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr hv)
    (by rw [rank,finrank_span_singleton nz])
  obtain ⟨t,eq⟩ := Submodule.mem_span_singleton.mp (span.symm ▸ hu)
  exact ⟨t,by simpa [norm_smul,mem_sphere_zero_iff_norm.mp u.property,mem_sphere_zero_iff_norm.mp v.property]
    using congrArg norm eq,eq.symm⟩

def gapTransversePairing (d v u : Space 3) : ℝ := ⟪u,v⟫-⟪v,d⟫*⟪u,d⟫

theorem GapNullBall.page_angles {Ω F a R} (S : GapNullBall Ω F a R) {b : Space 3}
    (hb : b ∈ ball a R) (ex : extremeOn Ω F b) (k j : Fin 3)
    (different : gapFlatSpace Ω (F k) b ≠ gapFlatSpace Ω (F j) b) :
    ∃ δ>0, ∀ x ∈ ball b δ, extremeOn Ω F x → ∀ y ∈ ball b δ, extremeOn Ω F y →
      ∀ d v : Sphere 3, d.val ∈ gapFlatSpace Ω (F k) x → v.val ∈ gapFlatSpace Ω (F j) x →
      (∀ u : Sphere 3, u.val ∈ gapFlatSpace Ω (F k) y → 1/2 < |⟪u.val,d.val⟫|) ∧
      (∀ u : Sphere 3, u.val ∈ gapFlatSpace Ω (F j) y → gapTransversePairing d.val v.val u.val ≠ 0) := by
  let O := {z : Fin 4 → Sphere 3 | (1/2 : ℝ) < |⟪(z 2).val,(z 0).val⟫| ∧
    gapTransversePairing (z 0).val (z 1).val (z 3).val ≠ 0}
  have op : IsOpen O := by
    have c₁ : Continuous (fun z : Fin 4 → Sphere 3 => |⟪(z 2).val,(z 0).val⟫|) := by fun_prop
    have c₂ : Continuous (fun z : Fin 4 → Sphere 3 => gapTransversePairing (z 0).val (z 1).val (z 3).val) := by
      unfold gapTransversePairing; fun_prop
    exact (isOpen_lt continuous_const c₁).inter (isOpen_ne_fun c₂ continuous_const)
  let I : Fin 4 → Fin 3 := ![k,j,k,j]
  have rk := (S.flat_chord hb ex k).1
  have rj := (S.flat_chord hb ex j).1
  obtain ⟨δ,dp,valid⟩ := S.joint_direction_neighborhood hb ex I op (fun z mem => by
    have h0 : (z 0).val ∈ gapFlatSpace Ω (F k) b := mem 0
    have h1 : (z 1).val ∈ gapFlatSpace Ω (F j) b := mem 1
    obtain ⟨c,hc,cval⟩ := unit_multiple rk h0 (show (z 2).val ∈ _ from mem 2)
    obtain ⟨e,he,eval⟩ := unit_multiple rj h1 (show (z 3).val ∈ _ from mem 3)
    have norm (i : Fin 4) := mem_sphere_zero_iff_norm.mp (z i).property
    have selfInner (i : Fin 4) : ⟪(z i).val,(z i).val⟫=1 := by rw [real_inner_self_eq_norm_sq,norm]; norm_num
    have notCol : |⟪(z 0).val,(z 1).val⟫| ≠ 1 := by
      intro eq
      have unitEq : |⟪(z 0).val,(z 1).val⟫/(‖(z 0).val‖*‖(z 1).val‖)|=1 := by simpa [norm] using eq
      obtain ⟨_,s,sn,sv⟩ := (abs_real_inner_div_norm_mul_norm_eq_one_iff _ _).mp unitEq
      have n₁ : (z 1).val≠0 := fun e => by simpa [e] using norm 1
      have sp : ℝ ∙ (z 1).val=gapFlatSpace Ω (F j) b := Submodule.eq_of_le_of_finrank_le
        ((Submodule.span_singleton_le_iff_mem ..).mpr h1) (by rw [rj,finrank_span_singleton n₁])
      have inK : (z 1).val ∈ gapFlatSpace Ω (F k) b := sv ▸ (gapFlatSpace Ω (F k) b).smul_mem s h0
      exact different ((Submodule.eq_of_le_of_finrank_le (show gapFlatSpace Ω (F j) b ≤ gapFlatSpace Ω (F k) b from
        sp ▸ (Submodule.span_singleton_le_iff_mem ..).mpr inK) ((rk.trans rj.symm).le)).symm)
    constructor
    · rw [cval,real_inner_smul_left,selfInner,mul_one,hc]; norm_num
    · have e0 : e≠0 := by intro zero; simp [zero] at he
      have diff : 1-⟪(z 1).val,(z 0).val⟫^2 ≠ 0 := by
        intro h
        apply notCol
        rw [real_inner_comm]
        have sq := sq_abs ⟪(z 1).val,(z 0).val⟫
        nlinarith [abs_nonneg ⟪(z 1).val,(z 0).val⟫]
      unfold gapTransversePairing
      rw [eval,real_inner_smul_left,real_inner_smul_left,selfInner]
      convert mul_ne_zero e0 diff using 1 <;> ring)
  refine ⟨min δ (R-dist b a),lt_min dp (sub_pos.mpr hb),fun x hx ex y hy ey d v dx vx => ?_⟩
  have xδ := ball_subset_ball (min_le_left δ (R-dist b a)) hx
  have yδ := ball_subset_ball (min_le_left δ (R-dist b a)) hy
  have yr : y ∈ ball a R := (dist_triangle y b a).trans_lt (by
    linarith [(mem_ball.mp hy).trans_le (min_le_right δ (R-dist b a))])
  have base (u w : Sphere 3) (uy : u.val ∈ gapFlatSpace Ω (F k) y) (wy : w.val ∈ gapFlatSpace Ω (F j) y) :
      ![d,v,u,w] ∈ O := valid ![x,x,y,y] ![d,v,u,w] (fun t => by
    fin_cases t <;> first | exact ⟨xδ,ex,dx⟩ | exact ⟨xδ,ex,vx⟩ | exact ⟨yδ,ey,uy⟩ | exact ⟨yδ,ey,wy⟩)
  exact ⟨fun w hw => (base w (gapUnit _) hw (gapUnit_mem (S.flat_chord yr ey j).1)).1,
    fun w hw => (base (gapUnit _) w (gapUnit_mem (S.flat_chord yr ey k).1) hw).2⟩

end AFEquality.Parabolic
