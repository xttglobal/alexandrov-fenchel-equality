/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RawNoGapPatchSelection
import AFEquality.GapLengthRawApplication

/-! A local lower bound on every nonempty gap together with arbitrarily
short returns excludes all nonextreme points of the rulings in
a fixed neighborhood. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module RuledQuadric
open scoped Topology

theorem GapNullBall.subball {Ω F b R} (S : GapNullBall Ω F b R) {x : Space 3} {r : ℝ}
    (rp : 0<r) (room : closedBall x r⊆ball b R) : GapNullBall Ω F x r := by
  have compact := (isCompact_closedBall b R).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have mass := mixedMass_nonneg_and_mono S.open_domain isOpen_ball ⟨b,mem_ball_self S.positive⟩ compact
    (closure_ball_subset_closedBall.trans S.contains) isOpen_ball (ball_subset_closedBall.trans room) F S.convex
  exact ⟨rp,S.open_domain,room.trans (ball_subset_closedBall.trans S.contains),S.convex,
    (mass.2.trans_eq S.nullity).antisymm mass.1⟩

/-- No gaps near a selected center of short returns. -/
theorem GapNullBall.no_gaps_at_short_return_center {Ω F b R} (S : GapNullBall Ω F b R)
    (returns : rawShortReturnsAt Ω F b) (lower : localRulingGapBound Ω F b) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ<R/4 ∧ ∀ x∈ball b ρ, extremeOn Ω F x →
      ∀ j z, z∈ball b ρ → z∈gapRuling Ω (F j) x → extremeOn Ω F z := by
  obtain ⟨a,h,ap,hp,avoid⟩ := lower
  obtain ⟨c,cp,ret⟩ := returns h hp
  let ρ := min a (min c R)/8
  have rp : 0<ρ := div_pos (lt_min ap (lt_min cp S.positive)) (by norm_num)
  have ra : 8*ρ≤a := by dsimp [ρ]; linarith [min_le_left a (min c R)]
  have rc : 8*ρ≤c := by dsimp [ρ]; linarith [(min_le_right a _).trans (min_le_left c R)]
  have rr : 8*ρ≤R := by dsimp [ρ]; linarith [(min_le_right a _).trans (min_le_right c R)]
  refine ⟨ρ,rp,by linarith,?_⟩
  intro x xi ex j z zi onLine
  by_cases same : z=x
  · simpa [same] using ex
  let q := ‖z-x‖
  have qp : 0<q := norm_pos_iff.mpr (sub_ne_zero.mpr same)
  let v := SubspaceProduct.unitDirection (z-x) (sub_ne_zero.mpr same)
  have endpt : x+q • v.val=z := by
    change x+q • (q⁻¹ • (z-x))=z
    rw [smul_smul,mul_inv_cancel₀ qp.ne',one_smul,add_sub_cancel]
  let T := {t : ℝ | extremeOn Ω F (x+t • v.val)}
  have dir : v.val∈gapFlatSpace Ω (F j) x :=
    (gapFlatSpace Ω (F j) x).smul_mem _ (AffineSubspace.mem_mk'.mp onLine)
  have qtwo : q<2*ρ := by
    change ‖z-x‖<2*ρ
    rw [← dist_eq_norm]
    linarith [dist_triangle z b x,mem_ball.mp zi,dist_comm b x,mem_ball.mp xi]
  have xR := (ball_subset_ball (by linarith : ρ≤R)) xi
  have room t (ti : t∈Icc 0 q) : dist (x+t • v.val) x<R-dist x b := by
    rw [raw_unit_dist,abs_of_nonneg ti.1]
    linarith [mem_ball.mp xi,ti.2]
  have direction t (ti : t∈Icc 0 q) : v.val∈gapFlatSpace Ω (F j) (x+t • v.val) := by
    have wl : x+t • v.val∈gapRuling Ω (F j) x := AffineSubspace.mem_mk'.mpr
      (by simpa using (gapFlatSpace Ω (F j) x).smul_mem t dir)
    rw [((S.flat_chord xR ex j).2.choose_spec _ wl (room t ti)).1]
    exact dir
  have close t (ti : t∈Icc 0 q) : dist (x+t • v.val) b<3*ρ := by
    have tri := dist_triangle (x+t • v.val) x b
    rw [raw_unit_dist,abs_of_nonneg ti.1] at tri
    linarith [ti.2,mem_ball.mp xi]
  have shift (t s : ℝ) : (x+t • v.val)+s • v.val=x+(t+s) • v.val := by module
  have nz : v.val≠0 := by intro eq; simpa [eq] using mem_sphere_zero_iff_norm.mp v.property
  have last : q∈T := by
    apply line_no_gap_of_two_scales (h:=h) qp.le (by simpa [T] using ex)
      (S.closed_trace xR ex j dir nz isClosed_Icc room)
    · intro t ti te
      have idx := show t∈Icc 0 q from ⟨ti.1,ti.2.le⟩
      obtain ⟨s,si,se⟩ := ret (x+t • v.val) (mem_ball.mpr ((close _ idx).trans_le (by linarith))) te j v (direction t idx)
      refine ⟨s,si,?_⟩; change extremeOn Ω F (x+(t+s) • v.val); rwa [← shift]
    · rintro t ti te ⟨ε,ep,miss⟩ s si
      have idx := show t∈Icc 0 q from ⟨ti.1,ti.2.le⟩
      have gone := avoid (x+t • v.val) (mem_ball.mpr ((close _ idx).trans_le (by linarith))) te j v (direction _ idx)
        ⟨ε,ep,fun u hu => by rw [shift]; exact miss u hu⟩ s si
      simpa only [T,mem_setOf_eq,← shift] using gone
  change extremeOn Ω F (x+q • v.val) at last
  rwa [endpt] at last

/-- The no-gap patch can be selected in every prescribed ball at the
base. All original entry labels and the natural working ball are
retained. The variation premise is the tangent-plane variation along
double rulings. -/
theorem GapRulingWindow.raw_no_gap_patch_of_variation {Ω F b R} {S : GapNullBall Ω F b R} (W : GapRulingWindow S)
    (base : extremeOn Ω F b) (vary : GapRulingPlaneVariation) {ε : ℝ} (ep : 0<ε) :
    ∃ x∈ball b ε, extremeOn Ω F x ∧ ∃ ρ : ℝ, 0<ρ ∧ ball x ρ⊆ball b W.radius ∧
      ∀ z∈ball x ρ, extremeOn Ω F z → ∀ j y, y∈ball x ρ → y∈gapRuling Ω (F j) z → extremeOn Ω F y := by
  let c := min ε W.radius/4
  have cp : 0<c := div_pos (lt_min ep W.positive) (by norm_num)
  have ce : 4*c≤ε := by dsimp [c]; linarith [min_le_left ε W.radius]
  have cw : 4*c≤W.radius := by dsimp [c]; linarith [min_le_right ε W.radius]
  have cR : 2*c≤R := by linarith [W.small,S.positive]
  have perfect (j) (x) (xi : x∈ball b c) (xe : extremeOn Ω F x) :
      x∈closure (({z | extremeOn Ω F z} ∩ (gapRuling Ω (F j) x : Set (Space 3))) \ {x}) := by
    have xw := (ball_subset_ball (by linarith : c≤W.radius)) xi
    have lab := W.labels x xw xe
    obtain ⟨n,rfl⟩ := W.permutation.surjective j
    have pick : ∃ k, gapFlatSpace Ω (F (W.permutation n)) x ≠ gapFlatSpace Ω (F k) x := by
      fin_cases n
      · exact ⟨_,lab.2⟩
      · exact ⟨_,lab.2.symm⟩
      · exact ⟨_,lab.1 ▸ lab.2.symm⟩
    obtain ⟨k,diff⟩ := pick
    apply Metric.mem_closure_iff.mpr
    intro d dp
    obtain ⟨z,zi,zl,ze,ne⟩ := vary S (W.inside xw) xe _ k diff d dp
    exact ⟨z,⟨⟨ze,zl⟩,fun hz => ne (congrArg (gapTangentPlane Ω F _ k) (mem_singleton_iff.mp hz))⟩,
      (dist_comm z x) ▸ mem_ball.mp zi⟩
  obtain ⟨x,xi,xe,returns⟩ := S.select_short_return_center base cp cR perfect
  have domain : closedBall x c ⊆ ball b W.radius := fun y hy => mem_ball.mpr ((dist_triangle y x b).trans_lt
    (by linarith [mem_closedBall.mp hy,mem_ball.mp xi]))
  let localized := S.subball cp (domain.trans W.inside)
  let window : GapRulingWindow localized := ⟨W.permutation,c/16,div_pos cp (by norm_num),le_rfl,fun z zi =>
    W.labels z (domain (ball_subset_closedBall ((ball_subset_ball (by linarith : c/16≤c)) zi)))⟩
  have bound := window.uniform_local_gap_bound xe vary cp (fun h hp _ => returns h hp)
  obtain ⟨ρ,rp,small,prop⟩ := localized.no_gaps_at_short_return_center returns bound
  exact ⟨x,(ball_subset_ball (by linarith : c≤ε)) xi,xe,ρ,rp,
    (ball_subset_ball (by linarith : ρ≤c)).trans (ball_subset_closedBall.trans domain),prop⟩

/-- No-gap patch in every neighborhood of the original extreme of a
fixed-pair null ball. The optional auxiliary plane variation is
discharged by the odd- and double-ruling theorems. -/
theorem GapRulingWindow.raw_no_gap_patch {Ω F b R} {S : GapNullBall Ω F b R} (W : GapRulingWindow S)
    (base : extremeOn Ω F b) {ε : ℝ} (ep : 0<ε) :
    ∃ x∈ball b ε, extremeOn Ω F x ∧ ∃ ρ : ℝ, 0<ρ ∧ ball x ρ⊆ball b W.radius ∧
      ∀ z∈ball x ρ, extremeOn Ω F z → ∀ j y, y∈ball x ρ → y∈gapRuling Ω (F j) z → extremeOn Ω F y :=
  W.raw_no_gap_patch_of_variation base gap_ruling_plane_variation ep

end AFEquality.Parabolic
