/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapIncidenceExclusion
import AFEquality.GapLengthRawChords
import AFEquality.RuledQuadricDenseChords

/-! Direct use of the uniform pre-normalization incidence square in a
mixed-null ball. Intrinsic flat germs give the full
affine chords, and quadric germs extend to the whole affine lines. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter Module RuledQuadric
open scoped Topology

/-- Full chord and exact one-dimensional flat at every extreme point
of the inner ball. All function and nullity hypotheses are on the
original domain. -/
theorem GapNullBall.inner_line_affinity {Ω G R} (S : GapNullBall Ω G 0 R) {r : ℝ} (room : 3*r≤R)
    {x : Space 3} (xi : x ∈ ball (0 : Space 3) r) (extreme : extremeOn Ω G x) (j : Fin 3) (v : Sphere 3)
    (flat : v.val ∈ gapFlatSpace Ω (G j) x) :
    lineAffinity r (G j) x v ∧ ∀ d ∈ flatDirectionsOn (ball 0 r) (G j) x, ∃ s : ℝ, d=s • v.val := by
  have distx := mem_ball.mp xi
  have positive : 0<r := dist_nonneg.trans_lt distx
  have rr : r≤R := by linarith
  have small : ball (0 : Space 3) r⊆Ω := (ball_subset_ball rr).trans (ball_subset_closedBall.trans S.contains)
  obtain ⟨rank,p,whole⟩ := S.flat_chord ((ball_subset_ball rr) xi) extreme j
  constructor
  · refine ⟨p v.val,G j x,fun t ti => ?_⟩
    have line : x+t • v.val ∈ gapRuling Ω (G j) x := by
      apply AffineSubspace.mem_mk'.mpr
      change x+t • v.val-x ∈ gapFlatSpace Ω (G j) x
      rw [add_sub_cancel_left]
      exact (gapFlatSpace Ω (G j) x).smul_mem _ flat
    have inside := mem_ball.mp ti
    have triangle := dist_triangle (x+t • v.val) 0 x
    rw [dist_comm 0 x] at triangle
    have value := (whole (x+t • v.val) line (by linarith)).2.1
    rw [add_sub_cancel_left,map_smul,smul_eq_mul] at value
    linarith
  · have vn : v.val≠0 := by intro eq; simpa [eq] using mem_sphere_zero_iff_norm.mp v.property
    have eq : ℝ ∙ v.val=gapFlatSpace Ω (G j) x := Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem ..).mpr flat) (by rw [rank,finrank_span_singleton vn])
    intro d hd
    obtain ⟨t,tp,plus,minus,mid⟩ := hd
    have member : d ∈ gapFlatSpace Ω (G j) x :=
      Submodule.subset_span (show d ∈ flatDirectionsOn Ω (G j) x from ⟨t,tp,small plus,small minus,mid⟩)
    obtain ⟨a,h⟩ := Submodule.mem_span_singleton.mp (eq.symm ▸ member)
    exact ⟨a,h.symm⟩

/-- The pre-normalization, fixed-width grid in a null ball
supplies every analytic and rigidity field of the off-piece square;
only its geometric incidence data and the original intrinsic flat
membership are used. -/
def GapNullBall.offPieceIncidenceSquare {Ω G R} (S : GapNullBall Ω G 0 R)
    {r δ : ℝ} (room : 3*r≤R) (positive : 0<δ) {y : Space 3} (yi : y ∈ ball (0 : Space 3) r)
    (ye : extremeOn Ω G y) (e : Sphere 3) (base : e.val ∈ gapFlatSpace Ω (G 1) y)
    (D : ℝ → Sphere 3) (V : ℝ → ℝ → Sphere 3) (J : Set ℝ) (interval : (interior J).Nonempty)
    (bounded : J⊆Icc (-δ) δ) (M : Transformation)
    (extreme : ∀ s ∈ interior J, ∀ t ∈ Ioo (-δ) δ, (y+s • e.val)+t • (D s).val ∈ {z | extremeOn Ω G z} ∩ ball 0 r)
    (odd : ∀ s ∈ interior J, (D s).val ∈ gapFlatSpace Ω (G 0) (y+s • e.val))
    (double : ∀ s ∈ interior J, ∀ t ∈ Ioo (-δ) δ, (V s t).val ∈ gapFlatSpace Ω (G 1) ((y+s • e.val)+t • (D s).val))
    (continuous : ∀ s ∈ interior J, ContinuousOn (V s) (Ioo (-δ) δ))
    (transverse : ∀ s ∈ interior J, ∀ t ∈ Ioo (-δ) δ, (V s t).val ∉ ℝ ∙ (D s).val)
    (odd_germ : ∀ s ∈ interior J, ∀ᶠ t : ℝ in 𝓝 0, splitForm (M ((y+s • e.val)+t • (D s).val,1))=0)
    (double_germ : ∀ s ∈ interior J, ∀ t ∈ Ioo (-δ) δ, ∀ᶠ u : ℝ in 𝓝 0,
      splitForm (M (((y+s • e.val)+t • (D s).val)+u • (V s t).val,1))=0) :
    OffPieceIncidenceSquare r δ {z | extremeOn Ω G z} (G 0) (G 1) y := by
  have atZero : (0:ℝ)∈Ioo (-δ) δ := ⟨neg_lt_zero.mpr positive,positive⟩
  have atStem (s) (sj : s ∈ interior J) : y+s • e.val ∈ {z | extremeOn Ω G z} ∩ ball 0 r := by simpa using extreme _ sj 0 atZero
  have oddLine s sj := S.inner_line_affinity room (atStem s sj).2 (atStem s sj).1 0 (D s) (odd s sj)
  have dbl s sj t ti := S.inner_line_affinity room (extreme s sj t ti).2 (extreme s sj t ti).1 1 (V s t) (double s sj t ti)
  exact ⟨e,D,V,J,M,interval,bounded,(S.inner_line_affinity room yi ye 1 e base).1,fun s sj => (atStem s sj).2,
    fun s sj => (oddLine s sj).1,fun s sj => split_line_of_germ M _ _ (odd_germ s sj),extreme,continuous,transverse,
    fun s sj t ti => (dbl s sj t ti).1,fun s sj t ti => split_line_of_germ M _ _ (double_germ s sj t ti),
    fun s sj t ti => (dbl s sj t ti).2⟩

end AFEquality.Parabolic
