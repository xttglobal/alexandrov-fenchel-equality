/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawChords

/-! Crossings and nonextreme germs of the double ruling, expressed in
the original domain of the three convex functions. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module RuledQuadric

private theorem line_le_of_common {T U : Submodule ℝ (Space 3)} (rk : finrank ℝ T=1)
    {d : Space 3} (hd : d ≠ 0) (ht : d ∈ T) (hu : d ∈ U) : T ≤ U := by
  have line : ℝ ∙ d = T := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr ht) (by rw [rk,finrank_span_singleton hd])
  exact line ▸ (Submodule.span_singleton_le_iff_mem ..).mpr hu

/-- One possibly planar flat and two lines satisfy all proper subtuple
tests. The full subtuple test then asks whether there is a common direction. -/
theorem gapExtreme_of_two_lines {Ω : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ} {z : Space 3}
    (ho : IsOpen Ω) (hf : ∀ j, ConvexOn ℝ Ω (F j)) (hz : z ∈ Ω) (odd : Fin 3)
    (one : ∀ j, j ≠ odd → finrank ℝ (gapFlatSpace Ω (F j) z) ≤ 1)
    (two : finrank ℝ (gapFlatSpace Ω (F odd) z) ≤ 2)
    (common : ∀ d, (∀ j, d ∈ gapFlatSpace Ω (F j) z) → d=0) : extremeOn Ω F z := by
  classical
  intro I ne
  let H := gapFlatSpace Ω (∑ j ∈ I,F j) z
  change finrank ℝ H + I.card ≤ 3
  have le (j) (hj : j ∈ I) : H ≤ gapFlatSpace Ω (F j) z :=
    Submodule.span_mono (fun d hd => (flatDirectionsOn_sum ho (hf 0).1 hz F hf I d).mp hd j hj)
  have bound := I.card_le_univ.trans_eq (Fintype.card_fin 3)
  by_cases big : I.card=3
  · have all := I.eq_univ_of_card (big.trans (Fintype.card_fin 3).symm)
    have bot : H=⊥ := eq_bot_iff.mpr (fun d hd => by
      rw [Submodule.mem_bot]; exact common d (fun j => le j (all ▸ Finset.mem_univ _) hd))
    rw [bot,finrank_bot,big]
  · by_cases single : I ⊆ {odd}
    · have count : I.card ≤ 1 := (Finset.card_le_card single).trans_eq (Finset.card_singleton _)
      obtain ⟨j,hj⟩ := ne
      have eq : j=odd := Finset.mem_singleton.mp (single hj)
      have h := (Submodule.finrank_mono (le odd (eq ▸ hj))).trans two
      omega
    · obtain ⟨j,hj,dif⟩ := Finset.not_subset.mp single
      have h := (Submodule.finrank_mono (le j hj)).trans (one j (by simpa using dif))
      omega

private theorem perm_tail {σ : Equiv.Perm (Fin 3)} {k : Fin 3} (hk : k ≠ σ 0) :
    k=σ 1 ∨ k=σ 2 := by
  obtain ⟨l,rfl⟩ := σ.surjective k
  fin_cases l <;> simp_all

theorem GapNullBall.mixed_rulings_distinct {Ω F a R} (S : GapNullBall Ω F a R)
    {x y : Space 3} (hy : y ∈ ball a R) (ey : extremeOn Ω F y) (odd dbl : Fin 3)
    (different : gapFlatSpace Ω (F odd) x ≠ gapFlatSpace Ω (F dbl) x)
    (near : dist x y < R-dist y a) : gapRuling Ω (F odd) x ≠ gapRuling Ω (F dbl) y := by
  intro eq
  have xon : x ∈ gapRuling Ω (F dbl) y := eq ▸ AffineSubspace.self_mem_mk' x _
  have same := eq.trans (S.ruling_at hy ey dbl xon near).symm
  have dirs := congrArg AffineSubspace.direction same
  exact different (by simpa only [gapRuling,AffineSubspace.direction_mk'] using dirs)

/-- A crossing of the odd and the double ruling is
itself extreme. The conclusion also identifies both rulings there. -/
theorem GapNullBall.mixed_crossing {Ω F a R} (S : GapNullBall Ω F a R)
    (σ : Equiv.Perm (Fin 3)) {x y z : Space 3} (hx : x ∈ ball a R) (hy : y ∈ ball a R)
    (ex : extremeOn Ω F x) (ey : extremeOn Ω F y)
    (different : gapFlatSpace Ω (F (σ 0)) x ≠ gapFlatSpace Ω (F (σ 1)) x)
    (doubled : gapFlatSpace Ω (F (σ 1)) y = gapFlatSpace Ω (F (σ 2)) y)
    (xy : dist x y < R-dist y a)
    (xz : z ∈ gapRuling Ω (F (σ 0)) x) (yz : z ∈ gapRuling Ω (F (σ 1)) y)
    (rx : dist z x < R-dist x a) (ry : dist z y < R-dist y a) :
    extremeOn Ω F z ∧ gapRuling Ω (F (σ 0)) z = gapRuling Ω (F (σ 0)) x ∧
      gapRuling Ω (F (σ 1)) z = gapRuling Ω (F (σ 1)) y := by
  let T (k : Fin 3) := gapFlatSpace Ω (F (σ k)) z
  have ztwo : z ∈ gapRuling Ω (F (σ 2)) y := by simpa only [gapRuling,← doubled] using yz
  have p := S.ruling_at hx ex (σ 0) xz rx
  have q := S.ruling_at hy ey (σ 1) yz ry
  have q' := S.ruling_at hy ey (σ 2) ztwo ry
  have ranks (k : Fin 3) : finrank ℝ (T k) = 1 := by
    fin_cases k
    · obtain ⟨rank,_,along⟩ := S.flat_chord hx ex (σ 0)
      exact (congrArg (fun U : Submodule ℝ (Space 3) => finrank ℝ U) (along z xz rx).1).trans rank
    · obtain ⟨rank,_,along⟩ := S.flat_chord hy ey (σ 1)
      exact (congrArg (fun U : Submodule ℝ (Space 3) => finrank ℝ U) (along z yz ry).1).trans rank
    · obtain ⟨rank,_,along⟩ := S.flat_chord hy ey (σ 2)
      exact (congrArg (fun U : Submodule ℝ (Space 3) => finrank ℝ U) (along z ztwo ry).1).trans rank
  have diff : T 0 ≠ T 1 := by
    intro eq
    apply S.mixed_rulings_distinct hy ey _ _ different xy
    exact p.symm.trans ((congrArg (AffineSubspace.mk' z) eq).trans q)
  have hz : z ∈ Ω := S.contains (ball_subset_closedBall (show z ∈ ball a R from
    (dist_triangle z x a).trans_lt (by linarith)))
  refine ⟨gapExtreme_of_two_lines S.open_domain S.convex hz (σ 0) ?_ ((ranks 0).le.trans (by decide))
    ?_,p,q⟩
  · intro j _
    obtain ⟨k,rfl⟩ := σ.surjective j
    exact (ranks k).le
  · intro d h
    by_contra nz
    exact diff (Submodule.eq_of_le_of_finrank_le (line_le_of_common (ranks 0) nz (h (σ 0)) (h (σ 1)))
      ((ranks 1).trans (ranks 0).symm).le)

/-- On a double ruling every nonextreme point has the base direction
in all three flats (double-line case of the chord dichotomy). -/
theorem GapNullBall.double_nonextreme {Ω F a R} (S : GapNullBall Ω F a R)
    (σ : Equiv.Perm (Fin 3)) {x z : Space 3} (hx : x ∈ ball a R) (ex : extremeOn Ω F x)
    (pair : gapFlatSpace Ω (F (σ 1)) x = gapFlatSpace Ω (F (σ 2)) x)
    (xz : z ∈ gapRuling Ω (F (σ 1)) x) (near : dist z x < R-dist x a)
    (nonext : ¬extremeOn Ω F z) :
    ∀ j, gapFlatSpace Ω (F (σ 1)) x ≤ gapFlatSpace Ω (F j) z := by
  obtain ⟨rank,_,chord⟩ := S.flat_chord hx ex (σ 1)
  have at1 := chord z xz near
  obtain ⟨_,_,chord2⟩ := S.flat_chord hx ex (σ 2)
  have ztwo : z ∈ gapRuling Ω (F (σ 2)) x := by simpa only [gapRuling,← pair] using xz
  have at2 := (chord2 z ztwo near).1.trans pair.symm
  have hz : z ∈ Ω := S.contains (ball_subset_closedBall (show z ∈ ball a R from
    (dist_triangle z x a).trans_lt (by linarith)))
  by_contra! miss
  obtain ⟨k,hk⟩ := miss
  apply nonext (gapExtreme_of_two_lines S.open_domain S.convex hz (σ 0) ?_
    (at1.2.2 _ (σ.injective.ne (by decide))) ?_)
  · intro j hj
    rcases perm_tail hj with rfl|rfl
    · rw [at1.1,rank]
    · rw [at2,rank]
  · intro d all
    by_contra nz
    exact hk (line_le_of_common rank nz (at1.1 ▸ all (σ 1)) (all k))

end AFEquality.Parabolic
