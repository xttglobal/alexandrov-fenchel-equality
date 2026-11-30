/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PartnerPlaneDirection
import AFEquality.GapLengthRawCrossings

/-! The chord dichotomy in the original open domain of the three convex
functions. This applies to any of the three rulings of an extreme point. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric MeasureTheory Module Extrusion RuledQuadric

theorem exists_perm_first_two (j k : Fin 3) (ne : j≠k) :
    ∃ σ : Equiv.Perm (Fin 3), σ 0=j ∧ σ 1=k := by
  let e := Equiv.swap (0 : Fin 3) j
  have at0 : e 0=j := by simp [e]
  have nz : e.symm k≠0 := by intro eq; exact ne ((e.apply_symm_apply k).symm.trans (congrArg e eq) |>.trans at0).symm
  refine ⟨(Equiv.swap (1 : Fin 3) (e.symm k)).trans e,?_,?_⟩
  · simp [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3)≠1) nz.symm,at0]
  · simp

/-- Every two-dimensional partner flat at a point of the base chord
contains its direction. The base and partner are arbitrary distinct entries. -/
theorem GapNullBall.partner_plane_contains {Ω F a R} (S : GapNullBall Ω F a R) {x y : Space 3}
    (hx : x ∈ ball a R) (ext : extremeOn Ω F x) (j k : Fin 3) (ne : j≠k)
    (onLine : y ∈ gapRuling Ω (F j) x) (near : dist y x < R-dist x a)
    (plane : finrank ℝ (gapFlatSpace Ω (F k) y)=2) :
    gapFlatSpace Ω (F j) x ≤ gapFlatSpace Ω (F k) y := by
  let r := R-dist x a
  have hr : 0<r := sub_pos.mpr hx
  let i : Fin 4 := 0
  obtain ⟨B⟩ := S.centered_chart i x hr (by dsimp [r]; linarith)
  obtain ⟨σ,first,second⟩ := exists_perm_first_two j k ne
  let C := B.bodies
  let M : Fin 3 → Body 4 := ![C j,C k,C (σ 2)]
  have reorder : C ∘ σ=M := by funext l; fin_cases l <;> simp [M,first,second,Function.comp_apply]
  have at0 : gnomonic i 0 ∈ extremeDirections C := (B.extremes 0 (mem_ball_self hr)).mpr (by simpa using ext)
  have reordered := extreme_is_subtuple C σ.toEmbedding at0
  change gnomonic i 0 ∈ extremeDirections (C ∘ σ) at reordered
  rw [reorder] at reordered
  have eq := SubspaceProduct.mixedArea_list_perm (C ∘ σ) C (σ.ofFn_comp_perm C)
  rw [reorder] at eq
  have result := null_chord_partner_planes i (C j) (C k) (C (σ 2)) hr reordered (eq.symm ▸ B.nullity)
  let v := y-x
  have hv : v ∈ ball 0 r := mem_ball_zero_iff.mpr (by simpa only [r,v,dist_eq_norm] using near)
  have base := B.flats j 0 (mem_ball_self hr)
  have atV := B.flats k v hv
  rw [add_zero] at base
  rw [show x+v=y by dsimp [v]; abel] at atV
  change ∀ z ∈ Submodule.span ℝ (symmetricFlatDirections (chartFunction i (C j)) 0), _ at result
  have on : v ∈ Submodule.span ℝ (symmetricFlatDirections (chartFunction i (C j)) 0) := by
    rw [base]; exact AffineSubspace.mem_mk'.mp onLine
  have out := result v on hv (by rw [atV]; exact plane)
  rwa [base,atV] at out

/-- On any base ruling, every nonextreme point has the direction of
that ruling in all three flats. -/
theorem GapNullBall.nonextreme_on_chord {Ω F a R} (S : GapNullBall Ω F a R) {x y : Space 3}
    (hx : x ∈ ball a R) (ext : extremeOn Ω F x) (j : Fin 3)
    (onLine : y ∈ gapRuling Ω (F j) x) (near : dist y x < R-dist x a)
    (nonext : ¬extremeOn Ω F y) : ∀ k, gapFlatSpace Ω (F j) x ≤ gapFlatSpace Ω (F k) y := by
  classical
  obtain ⟨rank,_,along⟩ := S.flat_chord hx ext j
  obtain ⟨same,_,upper⟩ := along _ onLine near
  intro k
  by_contra miss
  have diff : j≠k := fun eq => miss (eq ▸ same.ge)
  have one : finrank ℝ (gapFlatSpace Ω (F k) y) ≤ 1 := by
    have two := upper k diff.symm
    have neq : finrank ℝ (gapFlatSpace Ω (F k) y)≠2 := fun e => miss (S.partner_plane_contains hx ext j k diff onLine near e)
    omega
  obtain ⟨σ,j0,k1⟩ := exists_perm_first_two j k diff
  have third : σ 2≠j := j0 ▸ σ.injective.ne (by decide : (2 : Fin 3)≠0)
  have domain : y ∈ Ω := S.contains (ball_subset_closedBall (show y ∈ ball a R from (dist_triangle y x a).trans_lt (by linarith)))
  apply nonext (gapExtreme_of_two_lines S.open_domain S.convex domain (σ 2) ?_ (upper _ third) ?_)
  · intro h ne
    obtain ⟨l,rfl⟩ := σ.surjective h
    fin_cases l
    · change finrank ℝ (gapFlatSpace Ω (F (σ 0)) y) ≤ 1
      rw [j0,same,rank]
    · change finrank ℝ (gapFlatSpace Ω (F (σ 1)) y) ≤ 1
      rwa [k1]
    · exact (ne rfl).elim
  · intro d all
    by_contra nz
    have dt := all j
    rw [same] at dt
    have eq := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem d _).mpr dt)
      (by rw [rank,finrank_span_singleton nz])
    exact miss (eq ▸ (Submodule.span_singleton_le_iff_mem ..).mpr (all k))

end AFEquality.Parabolic
