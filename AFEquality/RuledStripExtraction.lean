/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledStripSections
import AFEquality.RuledStripPlane
import AFEquality.RuledStripSegmentDensity
import AFEquality.RulingGapDenseDoubleGerms

/-! Application of the transverse segments to the full-width
extreme-point grid. The split equation, both ruling families, and the
length of the second parameter all refer to the same grid. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter Module RuledQuadric
open scoped Topology

theorem ExtremeRulingGrid.quadricSubstrip_of_rectangle_segments {Ω G R r δ y}
    (P : ExtremeRulingGrid Ω G r δ y) (S : GapNullBall Ω G 0 R) (rr : r≤R) (dp : 0<δ) :
    let stem := fun s : ℝ => y+s • P.base.val
    let dir := fun s : ℝ => (P.odd s).val
    let B := fun st : ℝ × ℝ => stem st.1+st.2 • dir st.1
    (∀ {a b c d : ℝ}, a<b → c<d → Ioo a b ⊆ Ioo (-δ) δ → Ioo c d ⊆ Ioo (-δ) δ →
      Nonempty (TransverseGraph stem dir (Ioo a b) (Ioo c d)) ∧
        transverseSegmentIn Ω G (B '' (Ioo a b ×ˢ Ioo c d))) →
    (∀ {a b : ℝ}, a<b → Ioo a b ⊆ Ioo (-δ) δ → ∀ A : AffineSubspace ℝ (Space 3),
      finrank ℝ A.direction=2 → ¬∀ s∈Ioo a b, affineLine (stem s) (dir s) ⊆ A) →
    P.quadricSubstrip := by
  intro stem dir B sections twist
  have nz (v : Sphere 3) : v.val≠0 := fun h => by simpa [h] using mem_sphere_zero_iff_norm.mp v.property
  obtain ⟨a,b,ab,sub,M,roots⟩ := quadric_from_rectangle_sections y P.base.val (nz _) dir dp (fun s _ => nz _)
    (fun hab hcd left right => (sections hab hcd left right).1)
    (fun hab inc => nonplanar_fibres_of_affine (Set.nonempty_Ioo.mpr hab) stem dir (twist hab inc))
  let J := Ioo a b
  have inside : interior J=J := isOpen_Ioo.interior_eq
  have finite : J ⊆ Icc (-δ) δ := sub.trans Ioo_subset_Icc_self
  have some : (interior J).Nonempty := by rw [inside]; exact Set.nonempty_Ioo.mpr ab
  apply P.quadricSubstrip_of_dense_double_segments S rr some finite M
  · intro s hs t _
    exact roots s (interior_subset hs) t
  · let W := B '' (J ×ˢ Ioo (-δ) δ)
    let patch := {z : Space 3 | ∃ s∈interior J, ∃ t∈Ioo (-δ) δ, z=stem s+t • dir s}
    have eq : patch=W := by
      ext z
      constructor
      · rintro ⟨s,hs,t,ht,h⟩; exact ⟨(s,t),⟨interior_subset hs,ht⟩,h.symm⟩
      · rintro ⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩; exact ⟨s,by rwa [inside],t,ht,rfl⟩
    change ∀ z∈patch, z∈closure {w | extremeOn Ω G w ∧ ∃ u : Sphere 3,
      u.val ∈ gapFlatSpace Ω (G 1) w ∧ ∀ᶠ h : ℝ in 𝓝 0, w+h • u.val∈patch}
    rw [eq]
    have cdir : ContinuousOn dir J := continuous_subtype_val.comp_continuousOn (P.odd_continuous.mono finite)
    have c : ContinuousOn B (J ×ˢ Ioo (-δ) δ) :=
      (continuous_const.continuousOn.add (continuous_fst.continuousOn.smul continuous_const.continuousOn)).add
        (continuous_snd.continuousOn.smul (cdir.comp continuous_fst.continuousOn (fun _ h => h.1)))
    apply dense_double_segments_of_rectangles c
    · rintro _ ⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩
      exact (P.extreme s (finite hs) t (Ioo_subset_Icc_self ht)).1
    · intro l h u v lh uv left right
      exact (sections lh uv (left.trans sub) right).2

end AFEquality.Parabolic
