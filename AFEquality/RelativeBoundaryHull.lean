/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PartnerSupport
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-! Boundary generation for null mixed area in a chart ball. Only the
part of the boundary in the quadratic comparison support is needed.
This supplies the long partner contacts for the partner simplices. -/

noncomputable section
namespace AFEquality.Extrusion
open Set Metric MeasureTheory Parabolic

theorem mixed_contact_hull_on_sphere {m : ℕ} (i : Fin (m+2)) (K : Body (m+2)) (C : Fin m → Body (m+2))
    {r : ℝ} {x : Space (m+1)} (hx : x ∈ ball 0 r)
    (zero : (mixedAreaMeasure (Fin.cons K C)).toMeasure (gnomonic i '' ball 0 r)=0)
    (center : gnomonic i x ∈ (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support)
    {p : Space (m+1) →L[ℝ] ℝ} (hp : p ∈ subgradOn univ (chartFunction i K) x) :
    let M := gnomonic i ⁻¹' (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support
    x ∈ convexHull ℝ ((sphere 0 r ∩ M) ∩ contactSet univ (chartFunction i K) p) := by
  intro M
  let f := chartFunction i K
  have cf := continuousOn_univ.mp ((convexOn_chartFunction i K).continuousOn isOpen_univ)
  have closedM : IsClosed M := Measure.isClosed_support.preimage (continuous_gnomonic i)
  apply contact_hull_of_affine_bounds ((isCompact_sphere _ _).inter_right closedM) cf hp
  intro q b bounds
  by_contra! strict
  let ε := (q x+b-f x)/2
  have ep : 0 < ε := by dsimp [ε,f]; linarith
  let A := (closedBall 0 r ∩ M) ∩ {z | f z+ε ≤ q z+b}
  have closed : IsClosed A := (isClosed_closedBall.inter closedM).inter
    (isClosed_le (cf.add continuous_const) (q.continuous.add continuous_const))
  have inside : A ⊆ ball 0 r := by
    intro z hz
    apply mem_ball_zero_iff.mpr
    refine (mem_closedBall_zero_iff.mp hz.1.1).lt_of_ne ?_
    intro eq
    have h := bounds z ⟨mem_sphere_zero_iff_norm.mpr eq,hz.1.2⟩
    change _ ≤ f z at h
    have gap : f z+ε ≤ q z+b := hz.2
    linarith only [h,gap,ep]
  have xl := mem_ball_zero_iff.mp hx
  have pos := (norm_nonneg x).trans_lt xl
  obtain ⟨s,hs,sub⟩ := exists_pos_lt_subset_ball pos closed inside
  obtain ⟨a,ha,ar⟩ := exists_between (max_lt hs.2 xl)
  have xs : ‖x‖ < a := (le_max_right _ _).trans_lt ha
  have sa : s < a := (le_max_left _ _).trans_lt ha
  have affine := annular_affine_bound i K C q (b-ε) (hs.1.trans sa) ar
    (measure_mono_null (image_mono (ball_subset_ball ar.le)) zero) (x := x)
  have atX := affine (fun z hz zm => by
    change q z+(b-ε) ≤ f z
    by_contra! high
    have gap : f z+ε ≤ q z+b := by linarith only [high]
    exact hz.2 (ball_subset_ball sa.le (sub ⟨⟨ball_subset_closedBall hz.1,zm⟩,gap⟩))) (mem_ball_zero_iff.mpr xs) center
  change q x+(b-ε) ≤ f x at atX
  dsimp only [ε] at atX ep
  linarith

/-- Every partner at a point of the base chord has a contact flat
reaching the boundary sphere and of dimension between one and two. -/
theorem partner_boundary_at_chord (i : Fin 4) (K L J : Body 4) {r : ℝ} {x : Space 3}
    (inside : x ∈ ball 0 r)
    (nullity : (mixedAreaMeasure (![L,K,J] : Fin 3 → Body 4)).toMeasure (gnomonic i '' ball 0 r)=0)
    (inBase : gnomonic i x ∈ (mixedAreaMeasure (![ballBody _,L,J] : Fin 3 → Body 4)).toMeasure.support)
    (baseRank : Module.finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (chartFunction i K) x)) ≤ 1) :
    let μ := (mixedAreaMeasure (Fin.cons (ballBody _) (![K,J] : Fin 2 → Body 4))).toMeasure
    gnomonic i x ∈ μ.support ∧
    (∀ p ∈ subgradOn univ (chartFunction i L) x, x ∈ convexHull ℝ
      ((sphere 0 r ∩ gnomonic i ⁻¹' μ.support) ∩ contactSet univ (chartFunction i L) p)) ∧
    1 ≤ Module.finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (chartFunction i L) x)) ∧
    Module.finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (chartFunction i L) x)) ≤ 2 := by
  intro μ
  let A : Fin 3 → Body 4 := ![ballBody _,L,J]
  have upper (j : Fin 3) := flat_rank_lt_at_mixed_support i A inBase j
  have jk : Module.finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (chartFunction i J) x)) < 3 := upper 2
  have support := pair_comparison_support i (![K,J] : Fin 2 → Body 4) x baseRank (Nat.le_of_lt_succ jk)
  have hull := fun p hp => mixed_contact_hull_on_sphere i L (![K,J] : Fin 2 → Body 4) inside nullity support (p := p) hp
  refine ⟨support,hull,?_,Nat.le_of_lt_succ (upper 1)⟩
  by_contra! zero
  obtain ⟨p,hp⟩ := subgradOn_nonempty isOpen_univ (convexOn_chartFunction i L) (mem_univ x)
  obtain ⟨ι,hι,v,w,vertex,_,pos,sum,bar⟩ := eq_pos_convex_span_of_mem_convexHull (hull p hp)
  haveI : Nonempty ι := by
    by_contra! empty
    letI : IsEmpty ι := empty
    simp at sum
  obtain ⟨j⟩ := ‹Nonempty ι›
  have vert (k) := vertex (mem_range_self k)
  have hd := positive_contact_vertex_flat (convexOn_chartFunction i L) v (fun k => (vert k).2) w
    (fun k => (pos k).le) sum bar (pos j)
  have bot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ zero))
  have eq : v j-x=0 := (Submodule.mem_bot ℝ).mp (bot ▸ Submodule.subset_span hd)
  have on := (vert j).1.1
  rw [sub_eq_zero.mp eq] at on
  exact (mem_ball_zero_iff.mp inside).ne (mem_sphere_zero_iff_norm.mp on)

end AFEquality.Extrusion
