/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthNullBall

/-! The full affine chord and propagation of the flat subspace in the
original null ball. The other two entries have rank at most two everywhere
on the chord, including at nonextreme points. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module MeasureTheory Extrusion RuledQuadric
open scoped Topology

def gapRuling (Ω : Set (Space 3)) (f : Space 3 → ℝ) (x : Space 3) :=
  AffineSubspace.mk' x (gapFlatSpace Ω f x)

theorem GapNullBall.flat_chord {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x ∈ ball a R) (ext : extremeOn Ω F x) (j : Fin 3) :
    let T := gapFlatSpace Ω (F j) x
    finrank ℝ T = 1 ∧ ∃ p : Space 3 →L[ℝ] ℝ, ∀ y ∈ gapRuling Ω (F j) x,
      dist y x < R-dist x a →
      gapFlatSpace Ω (F j) y = T ∧ F j y = F j x + p (y-x) ∧
      ∀ k, k ≠ j → finrank ℝ (gapFlatSpace Ω (F k) y) ≤ 2 := by
  classical
  let r := R-dist x a
  have hr : 0<r := sub_pos.mpr hx
  let i : Fin 4 := 0
  obtain ⟨B⟩ := S.centered_chart i x hr (by dsimp [r]; linarith)
  let C := B.bodies
  let e := Equiv.swap (0 : Fin 3) j
  let tail (k : Fin 2) := C (e k.succ)
  have reorder : C ∘ e = Fin.cons (C j) tail := by
    funext k
    exact Fin.cases (by simp [e]) (fun _ => rfl) k
  have at0 : gnomonic i 0 ∈ extremeDirections C :=
    (B.extremes 0 (mem_ball_self hr)).mpr (by simpa using ext)
  have reordered := extreme_is_subtuple C e.toEmbedding at0
  change gnomonic i 0 ∈ extremeDirections (C ∘ e) at reordered
  rw [reorder] at reordered
  have eq := SubspaceProduct.mixedArea_list_perm (C ∘ e) C (e.ofFn_comp_perm C)
  rw [reorder] at eq
  obtain ⟨U,rank,along⟩ := null_extreme_flat_chord i (C j) tail hr reordered (eq.symm ▸ B.nullity)
  have spaces (k : Fin 3) (v : Space 3) (hv : v ∈ ball 0 r) :
      gapFlatSpace Ω (F k) (x+v) =
        Submodule.span ℝ (symmetricFlatDirections (chartFunction i (C k)) v) := by
    rw [B.flats k v hv]; rfl
  have orig : gapFlatSpace Ω (F j) x = U := by
    simpa only [add_zero,(along 0 U.zero_mem (mem_ball_self hr)).2.2,Submodule.span_eq]
      using spaces j 0 (mem_ball_self hr)
  obtain ⟨p,hp⟩ := subgradOn_nonempty isOpen_univ (convexOn_chartFunction i (C j)) (mem_univ 0)
  refine ⟨orig ▸ rank,p,?_⟩
  intro y hy hyx
  let v := y-x
  have mem : v ∈ U := orig ▸ (AffineSubspace.mem_mk'.mp hy)
  have vb : v ∈ ball 0 r := mem_ball_zero_iff.mpr (by simpa only [r,v,dist_eq_norm] using hyx)
  have xy : x+v=y := by simp [v,add_comm]
  obtain ⟨supp,sub,flat⟩ := along v mem vb
  have hv := contact_intercept (show v ∈ contactSet univ (chartFunction i (C j)) p from ⟨trivial,sub hp⟩)
    (show 0 ∈ contactSet univ (chartFunction i (C j)) p from ⟨trivial,hp⟩)
  have va := B.agrees j v (ball_subset_closedBall vb)
  have za := B.agrees j 0 (mem_closedBall_self hr.le)
  change chartFunction i (C j) v = _ at va
  change chartFunction i (C j) 0 = _ at za
  rw [va,za,xy,add_zero,map_zero] at hv
  refine ⟨by simpa only [xy,flat,Submodule.span_eq,orig] using spaces j v vb,by linarith,?_⟩
  intro k different
  obtain ⟨l,hl⟩ := e.surjective k
  obtain ⟨t,rt⟩ : ∃ t : Fin 2, t.succ=l := by
    apply Fin.cases (motive := fun l => e l=k → ∃ t : Fin 2, t.succ=l) ?_ (fun t _ => ⟨t,rfl⟩) l hl
    intro h
    exact (different (by simpa [e] using h.symm)).elim
  have ht : e t.succ=k := rt ▸ hl
  have bound := flat_rank_lt_at_mixed_support i (Fin.cons (ballBody _) tail) supp t.succ
  change finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (chartFunction i (C (e t.succ))) v)) < 3 at bound
  rw [ht,← spaces k v vb,xy] at bound
  omega

theorem GapNullBall.ruling_at {Ω F a R} (S : GapNullBall Ω F a R) {x y : Space 3}
    (hx : x ∈ ball a R) (ext : extremeOn Ω F x) (j : Fin 3)
    (hy : y ∈ gapRuling Ω (F j) x) (close : dist y x < R-dist x a) :
    gapRuling Ω (F j) y = gapRuling Ω (F j) x := by
  obtain ⟨_,_,along⟩ := S.flat_chord hx ext j
  change AffineSubspace.mk' y _ = _
  rw [(along y hy close).1]
  simpa only [gapRuling,AffineSubspace.direction_mk'] using
    AffineSubspace.mk'_eq (s := gapRuling Ω (F j) x) hy

theorem GapNullBall.same_kind_at_crossing {Ω F a R} (S : GapNullBall Ω F a R) {x y z : Space 3}
    (hx : x ∈ ball a R) (hy : y ∈ ball a R) (ex : extremeOn Ω F x) (ey : extremeOn Ω F y)
    (j : Fin 3) (xz : z ∈ gapRuling Ω (F j) x) (yz : z ∈ gapRuling Ω (F j) y)
    (rx : dist z x < R-dist x a) (ry : dist z y < R-dist y a) :
    gapRuling Ω (F j) x = gapRuling Ω (F j) y :=
  (S.ruling_at hx ex j xz rx).symm.trans (S.ruling_at hy ey j yz ry)

end AFEquality.Parabolic
