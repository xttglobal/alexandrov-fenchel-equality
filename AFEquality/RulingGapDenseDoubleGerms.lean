/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapIntrinsicQuadric
import AFEquality.NormalFormQuadricGerms

/-! The dense-germ step of the quadric patch construction, specialized
to the fixed-width grid. Density in the double entry is enough. The odd
direction and orientation of the limiting unit require no additional
hypotheses. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter RuledQuadric
open scoped Topology

/-- If double-flat germs on the given split form accumulate
at every point of the full transverse stroke, then the chosen double
unit lies on that form throughout the stroke. -/
theorem ExtremeRulingGrid.quadricSubstrip_of_dense_double_germs {Ω G R r δ y}
    (grid : ExtremeRulingGrid Ω G r δ y) (S : GapNullBall Ω G 0 R) (rr : r≤R)
    {J : Set ℝ} (some : (interior J).Nonempty) (sub : J⊆Icc (-δ) δ) (M : Transformation)
    (dense : ∀ s∈interior J, ∀ t∈Ioo (-δ) δ,
      (y+s • grid.base.val)+t • (grid.odd s).val∈closure {z | extremeOn Ω G z ∧
        ∃ u : Sphere 3, u.val ∈ gapFlatSpace Ω (G 1) z ∧
          ∀ᶠ h : ℝ in 𝓝 0, splitForm (M (z+h • u.val,1))=0}) : grid.quadricSubstrip := by
  refine ⟨J,M,some,sub,?_⟩
  intro s si t ti
  let z := (y+s • grid.base.val)+t • (grid.odd s).val
  have sj := sub (interior_subset si)
  have tj := Ioo_subset_Icc_self ti
  have ze := grid.extreme s sj t tj
  obtain ⟨v,span,line⟩ := quadric_flat_of_dense_germs S ((ball_subset_ball rr) ze.2) ze.1 M 1 (dense s si t ti)
  have chosen : (grid.double s t).val∈ℝ ∙ v.val := span ▸ grid.double_mem s sj t tj
  obtain ⟨k,eq⟩ := Submodule.mem_span_singleton.mp chosen
  apply Eventually.of_forall
  intro h
  rw [← eq,smul_smul]
  exact line (h*k)

/-- The same dense-germ step, with straight double segments in the strip
given directly in the original coordinates. The common polynomial is
only known on the strip swept by the odd lines. -/
theorem ExtremeRulingGrid.quadricSubstrip_of_dense_double_segments {Ω G R r δ y}
    (grid : ExtremeRulingGrid Ω G r δ y) (S : GapNullBall Ω G 0 R) (rr : r≤R)
    {J : Set ℝ} (some : (interior J).Nonempty) (sub : J⊆Icc (-δ) δ) (M : Transformation)
    (odd : ∀ s∈interior J, ∀ t∈Ioo (-δ) δ, splitForm (M ((y+s • grid.base.val)+t • (grid.odd s).val,1))=0)
    (dense : let patch := {z | ∃ s∈interior J, ∃ t∈Ioo (-δ) δ, z=(y+s • grid.base.val)+t • (grid.odd s).val}
      ∀ z∈patch, z∈closure {w | extremeOn Ω G w ∧ ∃ u : Sphere 3, u.val ∈ gapFlatSpace Ω (G 1) w ∧
        ∀ᶠ h : ℝ in 𝓝 0, w+h • u.val∈patch}) : grid.quadricSubstrip := by
  apply grid.quadricSubstrip_of_dense_double_germs S rr some sub M
  intro s si t ti
  apply closure_mono _ (dense _ ⟨s,si,t,ti,rfl⟩)
  rintro z ⟨ze,u,flat,germ⟩
  refine ⟨ze,u,flat,?_⟩
  filter_upwards [germ] with h hz
  obtain ⟨s',si',t',ti',eq⟩ := hz
  rw [eq]
  exact odd s' si' t' ti'

end AFEquality.Parabolic
