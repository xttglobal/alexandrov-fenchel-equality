/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawSlopes
import AFEquality.GapLengthRawGerms
import AFEquality.GapLengthRawStrip

/-! The local step for pairwise distinct rulings. Pairwise distinctness
is open on the extreme set. An oriented return at each such point fills
the whole ruling inside a smaller ball. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module RuledQuadric
open scoped Topology

/-- Three distinct lines at a null extreme either provide an independent
unit frame or span a single plane containing every entry's flat. -/
theorem GapNullBall.independent_or_coplanar {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x ∈ ball a R) (ex : extremeOn Ω F x)
    (inj : Function.Injective (fun j => gapFlatSpace Ω (F j) x)) :
    LinearIndependent ℝ (fun j => (gapUnit (gapFlatSpace Ω (F j) x)).val) ∨
      ∃ H : Submodule ℝ (Space 3), finrank ℝ H=2 ∧ ∀ j, gapFlatSpace Ω (F j) x ≤ H := by
  let T (j : Fin 3) := gapFlatSpace Ω (F j) x
  let u (j : Fin 3) := (gapUnit (T j)).val
  let H := Submodule.span ℝ (Set.range u)
  by_cases indep : LinearIndependent ℝ u
  · exact Or.inl indep
  have upper : finrank ℝ H ≤ 2 := by
    have small := mt (linearIndependent_iff_card_le_finrank_span (R:=ℝ) (b:=u)).mpr indep
    change ¬Fintype.card (Fin 3) ≤ finrank ℝ H at small
    rw [Fintype.card_fin] at small
    omega
  have rank (j) : finrank ℝ (T j)=1 := (S.flat_chord hx ex j).1
  have inside (j) : T j ≤ H := by
    have nonzero : u j≠0 := fun e => by
      have norm : ‖u j‖=1 := mem_sphere_zero_iff_norm.mp (gapUnit (T j)).property
      rw [e,norm_zero] at norm
      exact zero_ne_one norm
    have eq : ℝ ∙ u j=T j := Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem ..).mpr (gapUnit_mem (rank j))) (by rw [finrank_span_singleton nonzero,rank])
    rw [← eq]
    exact (Submodule.span_singleton_le_iff_mem ..).mpr (Submodule.subset_span (mem_range_self j))
  exact Or.inr ⟨H,(two_lines_fill_plane (rank 0) (rank 1) (inj.ne (by decide : (0:Fin 3)≠1))
    upper (inside 0) (inside 1)).2,inside⟩

theorem GapNullBall.injective_flats_near {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x ∈ ball a R) (ex : extremeOn Ω F x)
    (inj : Function.Injective (fun j => gapFlatSpace Ω (F j) x)) :
    ∀ᶠ y in 𝓝 x, extremeOn Ω F y → Function.Injective (fun j => gapFlatSpace Ω (F j) y) := by
  let T (j : Fin 3) := gapFlatSpace Ω (F j) x
  let D (j : Fin 3) := {u : Sphere 3 | u.val ∈ T j}
  have closed (j) : IsClosed (D j) := (T j).closed_of_finiteDimensional.preimage continuous_subtype_val
  have pair (j k : Fin 3) : ∀ᶠ y in 𝓝 x, extremeOn Ω F y →
      gapFlatSpace Ω (F j) y=gapFlatSpace Ω (F k) y → j=k := by
    by_cases eq : j=k
    · exact Eventually.of_forall (fun _ _ _ => eq)
    have dis : Disjoint (D j) (D k) := by
      apply disjoint_left.mpr
      intro u uj uk
      have nz : u.val≠0 := fun e => by simpa [e] using mem_sphere_zero_iff_norm.mp u.property
      have span (i : Fin 3) (mem : u.val∈T i) : ℝ ∙ u.val=T i :=
        Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr mem)
          (by rw [finrank_span_singleton nz,show finrank ℝ (T i)=1 from (S.flat_chord hx ex i).1])
      exact eq (inj ((span j uj).symm.trans (span k uk)))
    obtain ⟨U,V,ou,ov,ju,kv,apart⟩ := normal_separation (closed j) (closed k) dis
    filter_upwards [S.direction_continuity hx ex j ou (fun _ h => ju h),
      S.direction_continuity hx ex k ov (fun _ h => kv h),isOpen_ball.mem_nhds hx] with y inU inV hy ey same
    let v := gapUnit (gapFlatSpace Ω (F j) y)
    have mem : v.val∈gapFlatSpace Ω (F j) y := gapUnit_mem (S.flat_chord hy ey j).1
    exact (disjoint_left.mp apart (inU ey v mem) (inV ey v (same ▸ mem))).elim
  filter_upwards [Filter.eventually_all.mpr (fun j => Filter.eventually_all.mpr (pair j))] with y all ey j k same
  exact all j k ey same

theorem GapNullBall.no_gap_of_half_interval_returns {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x ∈ ball a R) (ex : extremeOn Ω F x)
    (inj : Function.Injective (fun j => gapFlatSpace Ω (F j) x))
    (returns : ∀ b ∈ ball a R, extremeOn Ω F b → Function.Injective (fun j => gapFlatSpace Ω (F j) b) →
      ∀ j : Fin 3, ∀ v ∈ gapFlatSpace Ω (F j) b, v≠0 → ∀ η>0, ∃ t ∈ Ioo (0:ℝ) η, extremeOn Ω F (b+t • v)) :
    ∃ ε>0, ε≤(R-dist x a)/4 ∧ ∀ y∈ball x ε, extremeOn Ω F y → ∀ j : Fin 3,
      ∀ z∈ball x ε, z∈gapRuling Ω (F j) y → extremeOn Ω F z := by
  obtain ⟨δ,dp,stable⟩ := Metric.mem_nhds_iff.mp (S.injective_flats_near hx ex inj)
  let ε := min δ ((R-dist x a)/4)
  have clear : 0<R-dist x a := sub_pos.mpr hx
  have ep : 0<ε := lt_min dp (by linarith)
  have small : ε≤(R-dist x a)/4 := min_le_right .. 
  have inside : ball x ε ⊆ ball a R := fun y hy => (dist_triangle y x a).trans_lt (by linarith [mem_ball.mp hy])
  refine ⟨ε,ep,small,?_⟩
  intro y hy ey j z hz line
  by_contra missing
  let v := z-y
  let P (t : ℝ) := y+t • v
  have eq1 : P 1=z := by simp [P,v]
  have nz : v≠0 := fun eq => missing ((sub_eq_zero.mp eq).symm ▸ ey)
  have dir : v∈gapFlatSpace Ω (F j) y := AffineSubspace.mem_mk'.mp line
  have bound (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : P t∈ball x ε := by
    have mem := (convex_ball x ε) hy hz (sub_nonneg.mpr ht.2) ht.1 (by ring)
    convert mem using 1 <;> dsimp [P,v] <;> module
  have near (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : dist (P t) y<R-dist y a := by
    linarith [mem_ball.mp (bound t ht),mem_ball.mp hy,dist_triangle (P t) x y,dist_comm x y,dist_triangle y x a]
  let E := Icc (0:ℝ) 1 ∩ {t : ℝ | extremeOn Ω F (P t)}
  have compact : IsCompact E := isCompact_Icc.of_isClosed_subset
    (S.closed_trace (inside hy) ey j dir nz isClosed_Icc near) inter_subset_left
  have nonempty : E.Nonempty := ⟨0,⟨le_rfl,zero_le_one⟩,by simpa [P] using ey⟩
  obtain ⟨t,ht,last⟩ := compact.exists_isMaxOn nonempty continuous_id.continuousOn
  have lt : t<1 := lt_of_le_of_ne ht.1.2 (by rintro rfl; exact missing (eq1 ▸ ht.2))
  have on : P t ∈ gapRuling Ω (F j) y :=
    AffineSubspace.mem_mk'.mpr (by simpa [P] using (gapFlatSpace Ω (F j) y).smul_mem t dir)
  have same := ((S.flat_chord (inside hy) ey j).2.choose_spec _ on (near t ht.1)).1
  obtain ⟨s,hs,back⟩ := returns (P t) (inside (bound t ht.1)) ht.2
    (stable (ball_subset_ball (min_le_left ..) (bound t ht.1)) ht.2) j v (same.symm ▸ dir) nz (1-t) (sub_pos.mpr lt)
  have sum : P t+s • v=P (t+s) := by dsimp [P]; module
  rw [sum] at back
  have later := last (show t+s∈E from ⟨⟨by linarith [ht.1.1,hs.1],by linarith [hs.2]⟩,back⟩)
  change t+s≤t at later
  linarith [hs.1]

end AFEquality.Parabolic
