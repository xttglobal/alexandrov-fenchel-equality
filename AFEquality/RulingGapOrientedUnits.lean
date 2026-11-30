/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapNormalizedPropagation
import AFEquality.GapLengthRawSlopes

/-! Positively oriented unit representatives of the intrinsic
ruling lines near a marked point. The projective continuity of a flat
line implies continuity of its oriented unit in this coordinate chart. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter Module RuledQuadric
open scoped Topology

def orientedRulingUnit (T : Submodule ℝ (Space 3)) (k : Fin 3) : Sphere 3 :=
  if (gapUnit T).val k<0 then oppositeRulingDirection (gapUnit T) else gapUnit T

theorem orientedRulingUnit_mem {T : Submodule ℝ (Space 3)} (rank : finrank ℝ T=1) (k : Fin 3) :
    (orientedRulingUnit T k).val∈T := by
  unfold orientedRulingUnit
  split
  · exact T.neg_mem (gapUnit_mem rank)
  · exact gapUnit_mem rank

theorem orientedRulingUnit_nonneg (T : Submodule ℝ (Space 3)) (k : Fin 3) :
    0≤(orientedRulingUnit T k).val k := by
  unfold orientedRulingUnit
  split <;> rename_i h
  · change 0≤ -(gapUnit T).val k
    linarith
  · exact le_of_not_gt h

/-- Within a nonsingular projective coordinate chart the flat
units, oriented to have positive k-th coordinate, are continuous on the
extreme set. -/
theorem GapNullBall.oriented_unit_continuous {Ω F a R} (S : GapNullBall Ω F a R)
    {x : Space 3} (xi : x∈ball a R) (ex : extremeOn Ω F x) (j k : Fin 3)
    (valid : ∀ u : Sphere 3, u.val∈gapFlatSpace Ω (F j) x → u.val k≠0) :
    ContinuousWithinAt (fun z => orientedRulingUnit (gapFlatSpace Ω (F j) z) k) {z | extremeOn Ω F z} x := by
  let T := gapFlatSpace Ω (F j) x
  let v := orientedRulingUnit T k
  have rank : finrank ℝ T=1 := (S.flat_chord xi ex j).1
  have inside : v.val∈T := orientedRulingUnit_mem rank k
  have vk : 0<v.val k := lt_of_le_of_ne (orientedRulingUnit_nonneg T k) (Ne.symm (valid v inside))
  have vn : v.val≠0 := by intro e; simpa [e] using mem_sphere_zero_iff_norm.mp v.property
  have span : ℝ ∙ v.val=T := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr inside) (by rw [rank,finrank_span_singleton vn])
  apply Metric.continuousWithinAt_iff.mpr
  intro ε ep
  let O := {u : Sphere 3 | u.val k<0} ∪ ball v ε
  have op : IsOpen O := (isOpen_lt ((PiLp.continuous_apply 2 _ k).comp continuous_subtype_val) continuous_const).union isOpen_ball
  have all (u : Sphere 3) (ui : u.val∈T) : u∈O := by
    by_cases neg : u.val k<0
    · exact Or.inl neg
    · obtain ⟨c,ce⟩ := Submodule.mem_span_singleton.mp (span.symm ▸ ui)
      have coordinate : c*v.val k=u.val k := congrArg (fun p : Space 3 => p k) ce
      have cp : 0≤c := by
        by_contra! cn
        exact neg (coordinate ▸ mul_neg_of_neg_of_pos cn vk)
      have norm_eq := congrArg norm ce
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg cp,mem_sphere_zero_iff_norm.mp v.property,
        mem_sphere_zero_iff_norm.mp u.property,mul_one] at norm_eq
      have same : u=v := Subtype.ext (by simpa [norm_eq] using ce.symm)
      exact Or.inr (by rw [same]; exact mem_ball_self ep)
  have near := S.direction_continuity xi ex j op all
  obtain ⟨δ,dp,enough⟩ := Metric.mem_nhds_iff.mp (near.and (isOpen_ball.mem_nhds xi))
  refine ⟨δ,dp,?_⟩
  intro z ez close
  obtain ⟨loc,zi⟩ := enough (mem_ball.mpr close)
  let v' := orientedRulingUnit (gapFlatSpace Ω (F j) z) k
  rcases loc ez v' (orientedRulingUnit_mem (S.flat_chord zi ez j).1 k) with neg | ball
  · exact False.elim ((not_lt_of_ge (orientedRulingUnit_nonneg _ k)) neg)
  · exact ball

/-- A single neighborhood provides continuous unit representatives of
the odd and both double line fields. The odd ruling uses the second
coordinate and the double rulings use the first. -/
theorem NormalizedEnvelope.oriented_units_near {Ω F R w r} (env : NormalizedEnvelope Ω F R w r)
    {b : Space 3} (bi : b∈ball (0 : Space 3) r) (level : height b=0) :
    let G := fun j => ballEnvelope 0 r (F j)
    let E := {z | extremeOn Ω G z}
    ∃ c : ℝ, 0<c ∧ ball b c⊆ball 0 r ∧ ∀ j : Fin 3,
      let k : Fin 3 := if j=0 then 1 else 0
      ContinuousOn (fun z => orientedRulingUnit (gapFlatSpace Ω (G j) z) k) (E∩ball b c) ∧
      ∀ z∈E∩ball b c, (orientedRulingUnit (gapFlatSpace Ω (G j) z) k).val∈gapFlatSpace Ω (G j) z := by
  let G := fun j => ballEnvelope 0 r (F j)
  let k (j : Fin 3) : Fin 3 := if j=0 then 1 else 0
  have S := env.gap_null_ball
  have rr : r≤R := by linarith [env.centered.positive,env.centered.clearance]
  have marked := env.centered.adapted b (ball_subset_closedBall bi) level
  have ruled := env.centered.replacement.ruled
  have extreme := ruled.extreme b marked
  have every (j : Fin 3) : ∀ᶠ z in 𝓝 b, extremeOn Ω G z →
      ∀ u : Sphere 3, u.val∈gapFlatSpace Ω (G j) z → u.val (k j)≠0 := by
    apply S.direction_continuity ((ball_subset_ball rr) bi) extreme j
      (isOpen_ne_fun ((PiLp.continuous_apply 2 _ (k j)).comp continuous_subtype_val) continuous_const)
    intro u hu
    have hf : u.val ∈ flatDirectionsOn Ω (G j) b := by
      rwa [← gapFlatSpace_coe S.open_domain (S.convex j) (ruled.inside marked)]
    have d := (ruled.ruling j b marked u.val).mp hf
    intro zero
    have eq : u.val=0 := by
      by_cases hj : j=0
      · simp only [k,hj,if_pos,graphRulingDirection] at zero d
        ext n; fin_cases n <;> simp_all
      · simp only [k,hj,if_neg,graphRulingDirection] at zero d
        ext n; fin_cases n <;> simp_all
    simpa [eq] using mem_sphere_zero_iff_norm.mp u.property
  obtain ⟨c,cp,members⟩ := Metric.mem_nhds_iff.mp
    ((Filter.eventually_all.mpr every).and (isOpen_ball.mem_nhds bi))
  refine ⟨c,cp,fun z hz => (members hz).2,?_⟩
  intro j
  constructor
  · intro z hz
    exact (S.oriented_unit_continuous ((ball_subset_ball rr) (members hz.2).2) hz.1 j (k j)
      ((members hz.2).1 j hz.1)).mono inter_subset_left
  · intro z hz
    exact orientedRulingUnit_mem (S.flat_chord ((ball_subset_ball rr) (members hz.2).2) hz.1 j).1 _

end AFEquality.Parabolic
