/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.IndependentGapPagesWedge
import Mathlib.Analysis.Real.Cardinality

/-! Every oriented half-ruling of an independent
extreme in a null ball contains another extreme. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module RuledQuadric
open scoped Topology

private theorem facing_eq_of_mem {T : Submodule ℝ (Space 3)} (one : finrank ℝ T=1) {w : Space 3}
    (wu : ‖w‖=1) (wd : w∈T) : gapFacing T w=w := by
  apply dist_eq_zero.mp
  rw [gapFacing_dist]
  rcases gap_unit_choices one (mem_sphere_zero_iff_norm.mp (gapUnit T).property) wu (gapUnit_mem one) wd with e|e
  · simp [e,dist_nonneg]
  · simp [e,dist_nonneg]

/-- Construct the returning pages along every nearby extreme on the
first standing ruling, then use separability to exclude the gap. -/
theorem GapNullBall.independent_frame_returns {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x∈ball a R) (ex : extremeOn Ω F x) {σ : Equiv.Perm (Fin 3)} (A : IndependentRulingFrame Ω F σ x)
    {η : ℝ} (ep : 0<η) : ∃ t∈Ioo (0:ℝ) η, extremeOn Ω F (x+t • A.basis 2) := by
  by_contra noReturn
  have gap : ∀ t∈Ioo (0:ℝ) η, ¬extremeOn Ω F (x+t • A.basis 2) := fun t ht et => noReturn ⟨t,ht,et⟩
  obtain ⟨δ,dp,h,hp,prop⟩ := S.independent_gap_propagates hx ex A ep gap
  let r := min δ ((R-dist x a)/2)
  have rp : 0<r := lt_min dp (half_pos (sub_pos.mpr hx))
  let L (t : ℝ) := x+t • A.basis 1
  let K := {t : ℝ | |t|<r ∧ extremeOn Ω F (L t)}
  have page (t : ℝ) (ht : t∈K) : ∃ O : Set (Space 3), IsOpen O ∧ O.Nonempty ∧
      ∀ z∈O, L t∈gapRuling Ω (F (σ 0)) z ∧ A.basis 1∉gapFlatSpace Ω (F (σ 0)) z := by
    have d : dist (L t) x=|t| := by simp [L,dist_eq_norm,norm_smul,A.unit]
    have near : dist (L t) x<R-dist x a := by
      rw [d]
      have lim : r≤(R-dist x a)/2 := min_le_right ..
      linarith [ht.1]
    have yb : L t∈ball a R := (dist_triangle _ x a).trans_lt (by linarith)
    have line : L t∈gapRuling Ω (F (σ 1)) x := AffineSubspace.mem_mk'.mpr (by simpa [L] using (gapFlatSpace Ω (F (σ 1)) x).smul_mem t (A.flat 1))
    have same := ((S.flat_chord hx ex _).2.choose_spec _ line near).1
    have facing : A.facing (L t) 1=A.basis 1 := facing_eq_of_mem (S.flat_chord yb ht.2 _).1 (A.unit 1) (same.symm ▸ A.flat 1)
    have carry := prop t (ht.1.trans_le (min_le_left ..)) (L t) rfl ht.2
    let τ := Equiv.swap (0:Fin 3) 1
    let u := A.facing (L t) ∘ τ
    let C := IndependentRulingFrame.ofIndependent (σ:=τ.trans σ) u (carry.1.comp τ τ.injective) (fun j => gapFacing_norm _ _)
      (fun j => gapFacing_mem (S.flat_chord yb ht.2 (σ (τ j))).1 _)
    have u0 : C.basis 0=A.basis 1 := by simpa only [C,IndependentRulingFrame.ofIndependent_apply,Function.comp_apply,show τ 0=1 from rfl,u] using facing
    have u2 : C.basis 2=A.facing (L t) 2 := by simp only [C,IndependentRulingFrame.ofIndependent_apply,u,Function.comp_apply,show τ 2=2 from rfl]
    have id1 : (τ.trans σ) 1=σ 0 := rfl
    obtain ⟨O,op,ne,inP⟩ := S.independent_gap_wedge yb ht.2 C hp (by
      intro s hs
      rw [u2]
      exact carry.2 s ⟨hs.1,hs.2.le⟩)
    exact ⟨O,op,ne,by simpa only [id1,u0] using inP⟩
  choose O op ne page using fun t : K => page t.val t.property
  have disj : Pairwise (fun s t : K => Disjoint (O s) (O t)) := by
    intro s t different
    apply Set.disjoint_left.mpr
    intro z zs zt
    have atS := page s z zs
    have atT := page t z zt
    have dv : L s.val-L t.val∈gapFlatSpace Ω (F (σ 0)) z := by
      simpa only [gapRuling,AffineSubspace.direction_mk',vsub_eq_sub] using AffineSubspace.vsub_mem_direction atS.1 atT.1
    have eq : L s.val-L t.val=(s.val-t.val) • A.basis 1 := by dsimp [L]; module
    rw [eq] at dv
    exact atS.2 (((gapFlatSpace Ω (F (σ 0)) z).smul_mem_iff (sub_ne_zero.mpr (fun h => different (Subtype.ext h)))).mp dv)
  have ct : K.Countable := Set.countable_coe_iff.mp (disj.countable_of_isOpen_disjoint op ne)
  obtain ⟨l,u,lt,fill⟩ := S.independent_page_arc hx ex A rp
  let θ (t : ℝ) := rulingPageSlope A.basis (A.facing (L t) 2)
  have covers : Ioo l u ⊆ θ '' K := by
    intro q hq
    obtain ⟨t,ht,et,e⟩ := fill _ hq
    exact ⟨t,⟨ht,et⟩,e⟩
  exact (not_le_of_gt lt) (Cardinal.Real.Ioo_countable_iff.mp ((ct.image θ).mono covers))

/-- The return statement for an independent extreme, with the choice of ruling
and sign unrestricted. -/
theorem GapNullBall.independent_ruling_returns {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x∈ball a R) (ex : extremeOn Ω F x) (d : Fin 3 → Space 3) (unit : ∀ j, ‖d j‖=1)
    (flat : ∀ j, d j∈gapFlatSpace Ω (F j) x) (ind : LinearIndependent ℝ d)
    (j : Fin 3) (e : Space 3) (eu : ‖e‖=1) (ed : e∈gapFlatSpace Ω (F j) x) {η : ℝ} (ep : 0<η) :
    ∃ t∈Ioo (0:ℝ) η, extremeOn Ω F (x+t • e) := by
  let σ := Equiv.swap (2:Fin 3) j
  have proj : σ 2=j := Equiv.swap_apply_left ..
  have returns (u : Fin 3 → Space 3) (un : ∀ i, ‖u i‖=1) (ft : ∀ i, u i∈gapFlatSpace Ω (F i) x)
      (indep : LinearIndependent ℝ u) : ∃ t∈Ioo (0:ℝ) η, extremeOn Ω F (x+t • u j) := by
    let A := IndependentRulingFrame.ofIndependent (σ:=σ) (u ∘ σ) (indep.comp σ σ.injective) (fun i => un _) (fun i => ft _)
    have val : A.basis 2=u j := by simp only [A,IndependentRulingFrame.ofIndependent_apply,Function.comp_apply,proj]
    simpa only [val] using S.independent_frame_returns hx ex A ep
  rcases gap_unit_choices (S.flat_chord hx ex j).1 eu (unit j) ed (flat j) with rfl|rfl
  · exact returns d unit flat ind
  · exact returns (-d) (fun i => by simpa using unit i) (fun i => (gapFlatSpace Ω (F i) x).neg_mem (flat i)) ind.neg

/-- The equivalent affine-segment formulation of the return statement. -/
theorem GapNullBall.no_common_affine_independent_ruling {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x∈ball a R) (ex : extremeOn Ω F x) (d : Fin 3 → Space 3) (unit : ∀ j, ‖d j‖=1)
    (flat : ∀ j, d j∈gapFlatSpace Ω (F j) x) (ind : LinearIndependent ℝ d)
    (j : Fin 3) (e : Space 3) (eu : ‖e‖=1) (ed : e∈gapFlatSpace Ω (F j) x) {η : ℝ} (ep : 0<η) :
    ¬∀ i, ∃ m c : ℝ, ∀ t∈Icc (0:ℝ) η, F i (x+t • e)=m*t+c := by
  intro affine
  let h := min η ((R-dist x a)/2)
  have room : 0<R-dist x a := sub_pos.mpr hx
  have hp : 0<h := lt_min ep (half_pos room)
  obtain ⟨t,ht,et⟩ := S.independent_ruling_returns hx ex d unit flat ind j e eu ed hp
  let y := x+t • e
  have inside {s : ℝ} (hs : s∈Ioo 0 h) : x+s • e∈ball a R := by
    have ds : dist (x+s • e) x=s := by simp [dist_eq_norm,norm_smul,eu,abs_of_pos hs.1]
    exact (dist_triangle _ x a).trans_lt (by rw [ds]; linarith [hs.2,show h≤(R-dist x a)/2 from min_le_right ..])
  have rank := flat_lines_of_null_extreme S.open_domain isOpen_ball ((isCompact_closedBall a R).of_isClosed_subset
    isClosed_closure closure_ball_subset_closedBall) (closure_ball_subset_closedBall.trans S.contains)
    F S.convex (inside ht) et S.nullity
  apply (norm_ne_zero_iff.mp (eu.trans_ne one_ne_zero)) (rank.2 e ?_)
  intro i
  obtain ⟨m,c,af⟩ := affine i
  let r := min t (h-t)/2
  have rp : 0<r := half_pos (lt_min ht.1 (sub_pos.mpr ht.2))
  have l : t-r∈Ioo 0 h := ⟨by dsimp [r]; linarith [min_le_left t (h-t),ht.1],by linarith [ht.2]⟩
  have u : t+r∈Ioo 0 h := ⟨by linarith [ht.1],by dsimp [r]; linarith [min_le_right t (h-t),ht.2]⟩
  have sub : Ioo 0 h⊆Icc 0 η := fun s hs => ⟨hs.1.le,hs.2.le.trans (min_le_left ..)⟩
  have plus : x+t • e+r • e=x+(t+r) • e := by module
  have minus : x+t • e-r • e=x+(t-r) • e := by module
  refine ⟨r,rp,plus.symm ▸ S.contains (ball_subset_closedBall (inside u)),minus.symm ▸ S.contains (ball_subset_closedBall (inside l)),?_⟩
  rw [plus,minus,af _ (sub u),af _ (sub l),af _ (sub ht)]
  ring

end AFEquality.Parabolic

