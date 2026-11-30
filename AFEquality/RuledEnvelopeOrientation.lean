/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledEnvelopeChart

/-! Select one orientation of the projectively normalized quadric on a whole
neighborhood of its marked extreme point. The old hypotheses do not label
either coordinate ruling. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter Module RuledQuadric Extrusion
open scoped Topology Classical

private def axisVector (h : Bool) (x : Space 3) :=
  if h then xyz 0 1 (x 0) else xyz 1 0 (x 1)

private def axisSpace (h : Bool) (x : Space 3) := ℝ ∙ axisVector h x

private theorem axis_ne (h : Bool) (x : Space 3) : axisVector h x ≠ 0 := by
  intro e
  cases h
  · simpa [axisVector] using congrArg (fun z : Space 3 => z 0) e
  · simpa [axisVector] using congrArg (fun z : Space 3 => z 1) e

private theorem axis_mem (h : Bool) (x d : Space 3) :
    d ∈ axisSpace h x ↔ if h then d 0=0 ∧ d 2=x 0*d 1 else d 1=0 ∧ d 2=x 1*d 0 := by
  change d ∈ ℝ ∙ axisVector h x ↔ _
  rw [Submodule.mem_span_singleton]
  cases h <;> simp only [axisVector,Bool.false_eq_true,ite_false,ite_true] <;> constructor
  · rintro ⟨s,rfl⟩
    simp [PiLp.smul_apply,mul_comm]
  · rintro ⟨zero,third⟩
    refine ⟨d 0,?_⟩
    ext j
    fin_cases j <;> simp [PiLp.smul_apply,zero,third,mul_comm]
  · rintro ⟨s,rfl⟩
    simp [PiLp.smul_apply,mul_comm]
  · rintro ⟨zero,third⟩
    refine ⟨d 1,?_⟩
    ext j
    fin_cases j <;> simp [PiLp.smul_apply,zero,third,mul_comm]

private theorem opposite_axis {h : Bool} {x : Space 3} : axisVector (!h) x ∉ axisSpace h x := by
  rw [axis_mem]
  cases h <;> simp [axisVector]

private theorem local_span_mem_iff {Ω : Set (Space 3)} (ho : IsOpen Ω) {f : Space 3 → ℝ}
    (hf : ConvexOn ℝ Ω f) {x : Space 3} (hx : x ∈ Ω) (d : Space 3) :
    d ∈ Submodule.span ℝ (flatDirectionsOn Ω f x) ↔ d ∈ flatDirectionsOn Ω f x := by
  obtain ⟨p,hp⟩ := subgradOn_nonempty ho hf hx
  rw [flatDirectionsOn_eq_lineGerms hf hx hp,Submodule.span_eq]
  rfl

/-- A rank-one flat whose line germ lies on the graph is one of its two
coordinate rulings. -/
private theorem axis_choice {Ω : Set (Space 3)} (ho : IsOpen Ω) {f : Space 3 → ℝ} (hf : ConvexOn ℝ Ω f)
    {x : Space 3} (hx : x ∈ Ω) (level : height x=0)
    (rank : finrank ℝ (Submodule.span ℝ (flatDirectionsOn Ω f x))=1)
    (germ : ∀ d ∈ flatDirectionsOn Ω f x, ∀ᶠ t : ℝ in 𝓝 0, height (x+t • d)=0) :
    ∃ h : Bool, Submodule.span ℝ (flatDirectionsOn Ω f x)=axisSpace h x := by
  let T := Submodule.span ℝ (flatDirectionsOn Ω f x)
  obtain ⟨d,mem,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show T ≠ ⊥ by
    intro e
    change finrank ℝ T=1 at rank
    rw [e,finrank_bot] at rank
    omega)
  have eq : ℝ ∙ d=T := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr mem)
    (by rw [finrank_span_singleton nz]; exact rank.le)
  rcases ruling_span_choice level nz (germ d ((local_span_mem_iff ho hf hx d).mp mem)) with h|h
  · exact ⟨true,eq.symm.trans h⟩
  · exact ⟨false,eq.symm.trans h⟩

private def axisUnit (h : Bool) (x : Space 3) : Sphere 3 :=
  SubspaceProduct.unitDirection (axisVector h x) (axis_ne _ _)

private theorem axisUnit_val (h : Bool) (x : Space 3) :
    (axisUnit h x).val = ‖axisVector h x‖⁻¹ • axisVector h x := rfl

private theorem axisUnit_cont (h : Bool) : Continuous (fun x => (axisUnit h x).val) := by
  have ac : Continuous (axisVector h) := by
    cases h
    · change Continuous (fun x : Space 3 => xyz 1 0 (x 1))
      unfold xyz
      fun_prop
    · change Continuous (fun x : Space 3 => xyz 0 1 (x 0))
      unfold xyz
      fun_prop
  simp only [axisUnit_val]
  exact (ac.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (axis_ne h x))).smul ac

private theorem no_axis_midpoint (f : Space 3 → ℝ) (h : Bool) {r : ℝ} (rp : 0<r)
    (base : Submodule.span ℝ (symmetricFlatDirections f 0)=axisSpace h 0) :
    ¬ midpointFlat f 0 (axisUnit (!h) 0) r := by
  intro flat
  have d : (axisUnit (!h) 0).val ∈ symmetricFlatDirections f 0 := ⟨r,rp,flat⟩
  have mem := Submodule.subset_span (R := ℝ) d
  rw [base,axisUnit_val] at mem
  exact opposite_axis (((axisSpace h 0).smul_mem_iff (inv_ne_zero (norm_ne_zero_iff.mpr (axis_ne (!h) 0)))).mp mem)

private theorem closed_axis_midpoint (f : Space 3 → ℝ) (hf : Continuous f) (h : Bool) (r : ℝ) :
    IsClosed {x : Space 3 | midpointFlat f x (axisUnit h x) r} := by
  have move : Continuous (fun x => r • (axisUnit h x).val) := (axisUnit_cont h).const_smul r
  have plus : Continuous (fun x => f (x+r • (axisUnit h x).val)) := hf.comp (continuous_id.add move)
  have minus : Continuous (fun x => f (x-r • (axisUnit h x).val)) := hf.comp (continuous_id.sub move)
  exact isClosed_eq (plus.add minus) (continuous_const.mul hf)

/-- A flat direction of an extreme point is detected on a chord of fixed
positive length. Thus if one of the two coordinate rulings is absent at
the origin it remains absent at nearby extreme points of the graph. -/
private theorem stable_axis {C : Fin 3 → Body 4} (i : Fin 4) {R : ℝ} (rp : 0 < R)
    (zero : mixedMongeAmpereMass univ (ball 0 R) (fun j => chartFunction i (C j))=0)
    (j : Fin 3) (h : Bool)
    (base : Submodule.span ℝ (symmetricFlatDirections (chartFunction i (C j)) 0)=axisSpace h 0) :
    ∀ᶠ x in 𝓝 (0 : Space 3), x ∈ functionExtremePoints (fun k => chartFunction i (C k)) →
      Submodule.span ℝ (symmetricFlatDirections (chartFunction i (C j)) x) ≠ axisSpace (!h) x := by
  let f := chartFunction i (C j)
  let S := {x : Space 3 | midpointFlat f x (axisUnit (!h) x) ((R/2)/2)}
  have fc : Continuous f := continuousOn_univ.mp ((convexOn_chartFunction i (C j)).continuousOn isOpen_univ)
  have absent : (0 : Space 3) ∈ Sᶜ := no_axis_midpoint f h (half_pos (half_pos rp)) base
  have closed : IsClosed S := closed_axis_midpoint f fc (!h) ((R/2)/2)
  have origin : (0 : Space 3) ∈ ball 0 (R/2) := mem_ball_self (half_pos rp)
  filter_upwards [closed.isOpen_compl.mem_nhds absent,isOpen_ball.mem_nhds origin] with x no hx
  intro he eq
  have room (y : Space 3) (hy : y ∈ ball 0 (R/2)) : x+y ∈ ball 0 R :=
    mem_ball_zero_iff.mpr ((norm_add_le x y).trans_lt (by linarith [mem_ball_zero_iff.mp hx,mem_ball_zero_iff.mp hy]))
  have mem : (axisUnit (!h) x).val ∈ Submodule.span ℝ (symmetricFlatDirections (chartFunction i (C j)) x) := by
    rw [eq,axisUnit_val]
    exact (axisSpace (!h) x).smul_mem _ (Submodule.mem_span_singleton_self _)
  have chord := (uniform_chords_on_null_chart i C isOpen_ball zero x he (half_pos rp) room j).2 (axisUnit (!h) x)
  exact no (chord.mp mem)

/-- The local orientation is constant for the three entries on the graph.
The marked odd line can be either coordinate ruling. -/
theorem labelled_axes_of_graph_germs {Ω : Set (Space 3)} (ho : IsOpen Ω)
    {F : Fin 3 → Space 3 → ℝ} (hf : ∀ i, ConvexOn ℝ Ω (F i)) {R : ℝ} (rp : 0 < R)
    (inc : closedBall 0 R ⊆ Ω) (zero : mixedMongeAmpereMass Ω (ball 0 R) F=0)
    (ext : ∀ x ∈ ball 0 R, height x=0 → extremeOn Ω F x)
    (germs : ∀ i x, x ∈ ball 0 R → height x=0 → ∀ d ∈ flatDirectionsOn Ω (F i) x,
      ∀ᶠ t : ℝ in 𝓝 0, height (x+t • d)=0)
    (pair : fixedDoublePair Ω F 0) :
    ∃ (h : Bool) (ε : ℝ), 0 < ε ∧ ε ≤ R ∧ ∀ x ∈ ball 0 ε, height x=0 → ∀ i d,
      d ∈ flatDirectionsOn Ω (F i) x ↔
      (if (if i=0 then h else !h) then d 0=0 ∧ d 2=x 0*d 1 else d 1=0 ∧ d 2=x 1*d 0) := by
  let D := ball (0 : Space 3) R
  let i : Fin 4 := 0
  choose C _ rep using fun j => exists_body_chart_eqOn i ho (isCompact_closedBall 0 R)
    inc (hf j) ⟨0,mem_closedBall_self rp.le⟩
  let G (j : Fin 3) := chartFunction i (C j)
  have hg j : ConvexOn ℝ univ (G j) := convexOn_chartFunction i _
  have sub : D ⊆ Ω := ball_subset_closedBall.trans inc
  have flat j {x : Space 3} (hx : x ∈ D) : symmetricFlatDirections (G j) x = flatDirectionsOn Ω (F j) x :=
    (flatDirectionsOn_univ _ _).symm.trans (local_flat_eq_of_agree isOpen_univ ho isOpen_ball
      (subset_univ _) sub hx (hg j) (hf j) ((rep j).mono ball_subset_closedBall))
  have globalExt {x : Space 3} (hx : x ∈ D) (lev : height x=0) : x ∈ functionExtremePoints G := by
    intro I ne
    have sums : symmetricFlatDirections (∑ j ∈ I,G j) x = flatDirectionsOn Ω (∑ j ∈ I,F j) x := by
      rw [← flatDirectionsOn_univ]
      ext d
      rw [flatDirectionsOn_sum isOpen_univ convex_univ (mem_univ _) G hg, flatDirectionsOn_sum ho (hf 0).1 (sub hx) F hf]
      simp only [← flat _ hx, flatDirectionsOn_univ]
    change finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (∑ j ∈ I,G j) x)) + I.card ≤ 3
    rw [sums]
    exact ext x hx lev I ne
  have null := (mixedMass_eq_of_agree_near isOpen_univ ho isOpen_ball (subset_univ _) sub
    (Subset.rfl : D ⊆ D) G F hg hf convex_univ (hf 0).1 (fun j => (rep j).mono ball_subset_closedBall)).trans zero
  have cl := closure_ball_subset_closedBall (x := (0 : Space 3)) (ε := R)
  have comp := (isCompact_closedBall (0 : Space 3) R).of_isClosed_subset isClosed_closure cl
  have choice (x : Space 3) (hx : x ∈ D) (lev : height x=0) (j : Fin 3) :
      ∃ b : Bool, entryFlatSpan Ω F j x = axisSpace b x :=
    axis_choice ho (hf j) (sub hx) lev
      ((flat_lines_of_null_extreme ho isOpen_ball comp (cl.trans inc) F hf hx (ext x hx lev) zero).1 j)
      (germs j x hx lev)
  have origin : (0 : Space 3) ∈ D := mem_ball_self rp
  have lev : height 0=0 := by simp [height]
  obtain ⟨h,odd⟩ := choice 0 origin lev 0
  obtain ⟨k,double⟩ := choice 0 origin lev 1
  have opp : k = !h := by
    have ne : k ≠ h := fun e => pair.2 (odd.trans (e ▸ double.symm))
    cases k <;> cases h <;> simp_all
  subst k
  let b (j : Fin 3) := if j=0 then h else !h
  have at0 (j : Fin 3) : entryFlatSpan Ω F j 0 = axisSpace (b j) 0 := by
    fin_cases j
    · exact odd
    · exact double
    · exact pair.1.symm.trans double
  have near (j : Fin 3) := stable_axis i rp null j (b j)
    (show Submodule.span ℝ (symmetricFlatDirections (G j) 0)=_ from
      (congrArg (Submodule.span ℝ) (flat j origin)).trans (at0 j))
  obtain ⟨s,sp,stay⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr near)
  refine ⟨h,min s R,lt_min sp rp,min_le_right ..,?_⟩
  intro x hx level j d
  have xin := ball_subset_ball (min_le_right s R) hx
  obtain ⟨c,which⟩ := choice x xin level j
  have excluded := stay (ball_subset_ball (min_le_left s R) hx) j (globalExt xin level)
  have agree : c=b j := by
    have ne : c ≠ !(b j) := fun eq => excluded ((congrArg (Submodule.span ℝ) (flat j xin)).trans (which.trans (congrArg (axisSpace · x) eq)))
    exact (show ∀ a b : Bool, a ≠ !b → a=b by decide) c (b j) ne
  rw [← local_span_mem_iff ho (hf j) (sub xin) d]
  change d ∈ entryFlatSpan Ω F j x ↔ _
  rw [which,agree]
  exact axis_mem _ _ _

end AFEquality.Parabolic
