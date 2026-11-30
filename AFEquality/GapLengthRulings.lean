/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthGeometry

/-! The gap-length hypothesis at an extreme point, on oriented unit ruling
lines and with a prescribed radius. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric

def rulingExtremeTrace (E : Set (Space 3)) (p v : Space 3) : Set ℝ :=
  {t | p+t • v ∈ E}

/-- The extreme-rank tests are invariant under the translation and
orthogonal change of variables of a page frame. -/
theorem functionExtremePoints_in_ruling_frame (F : Fin 3 → Space 3 → ℝ)
    (p : Space 3) (R : Space 3 ≃ₗᵢ[ℝ] Space 3) (z : Space 3) :
    z ∈ Extrusion.functionExtremePoints (fun i w => F i (p+R w)) ↔
      p+R z ∈ Extrusion.functionExtremePoints F := by
  have ranks (I : Finset (Fin 3)) :
      Module.finrank ℝ (Submodule.span ℝ (symmetricFlatDirections
        (∑ i ∈ I, fun w => F i (p+R w)) z)) =
      Module.finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (∑ i ∈ I, F i) (p+R z))) := by
    let G := ∑ i ∈ I, F i
    have sums : (∑ i ∈ I, fun w => F i (p+R w)) = fun w => G (p+R w) := by
      funext w
      simp [G]
    rw [sums]
    let S := symmetricFlatDirections (fun w => G (p+R w)) z
    have img : R '' S = symmetricFlatDirections G (p+R z) := by
      ext v
      obtain ⟨d,rfl⟩ := R.surjective v
      rw [R.injective.mem_set_image]
      change (∃ t > 0, G (p+R (z+t • d))+G (p+R (z-t • d))=2*G (p+R z)) ↔ _
      simp only [symmetricFlatDirections,mem_setOf_eq,map_add,map_sub,map_smul,
        ← add_assoc,← add_sub_assoc]
    have dim := (Submodule.equivMapOfInjective R.toLinearEquiv.toLinearMap R.injective
      (Submodule.span ℝ S)).finrank_eq
    rw [Submodule.map_span] at dim
    exact dim.trans (congrArg (fun U : Set (Space 3) => Module.finrank ℝ (Submodule.span ℝ U)) img)
  change (∀ I : Finset (Fin 3), I.Nonempty → _ + I.card ≤ 3) ↔ _
  constructor
  · intro hx I ne
    rw [← ranks I]
    exact hx I ne
  · intro hx I ne
    rw [ranks I]
    exact hx I ne

/-- Convert non-isolation on the ruling to non-isolation in
signed arclength. -/
theorem rulingTrace_accumulates {E : Set (Space 3)} {p : Space 3} (v : Sphere 3)
    (perfect : p ∈ closure ((E ∩ range (fun t : ℝ => p+t • v.val)) \ {p})) :
    ∀ δ > 0, ∃ t ∈ rulingExtremeTrace E p v.val, t ≠ 0 ∧ |t| < δ := by
  intro δ pos
  obtain ⟨q,⟨⟨eq,⟨t,rfl⟩⟩,neq⟩,near⟩ := Metric.mem_closure_iff.mp perfect δ pos
  have nz : t ≠ 0 := by
    rintro rfl
    simp at neq
  refine ⟨t,eq,nz,?_⟩
  rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    mem_sphere_zero_iff_norm.mp v.property,mul_one] at near
  exact near

/-- The far end supplied by the short-return property and relative
closedness suffices to instantiate a page construction. The input
construction is required only at two-sided gaps of length less than
ℓ. -/
private theorem page_of_return {T U : Set ℝ} {h ℓ : ℝ}
    (closed : IsClosed (Icc 0 ℓ ∩ T)) (returns : (Ioo 0 ℓ ∩ T).Nonempty)
    (frame : ∀ q ∈ Ioo 0 ℓ ∩ T, Disjoint (Ioo 0 q) T → HasGapLengthPage U h)
    (gap : ∃ ε > 0, Disjoint (Ioo 0 ε) T) : HasGapLengthPage U h := by
  obtain ⟨ε,pos,empty⟩ := gap
  obtain ⟨q,mem,inside,_,noExt⟩ := first_extreme_after_initial_gap pos empty closed returns
  exact frame q ⟨inside,mem⟩ noExt

/-- The gap-length bound in the unit directions used by the chart
library. `frames` is the Cartesian strip geometry at completed two-sided
gaps of either kind, whose far endpoints are obtained by the proof.
`perfect` is perfectness of the extreme trace, `closed` is linewise
closedness and `returns` is the short-return property. The scale
min(ρ'/4,r/5) is fixed before a gap is chosen. -/
theorem ruling_gap_length {E : Set (Space 3)} {p : Space 3} (v w : Sphere 3)
    {ρ' r ℓ : ℝ} (rhoPos : 0 < ρ') (radius : 0 < r)
    (perfect : p ∈ closure ((E ∩ range (fun t : ℝ => p+t • v.val)) \ {p}))
    (closed : ∀ d ∈ ({v.val,w.val,-w.val} : Set (Space 3)),
      IsClosed (Icc 0 ℓ ∩ rulingExtremeTrace E p d))
    (returns : ∀ d ∈ ({v.val,w.val,-w.val} : Set (Space 3)),
      (Ioo 0 ℓ ∩ rulingExtremeTrace E p d).Nonempty)
    (frames : ∀ d a : Space 3, ((d=v.val ∧ a=w.val) ∨ ((d=w.val ∨ d= -w.val) ∧ a=v.val)) →
      ∀ q ∈ Ioo 0 ℓ ∩ rulingExtremeTrace E p d, Disjoint (Ioo 0 q) (rulingExtremeTrace E p d) →
        HasGapLengthPage (rulingExtremeTrace E p a) (min (ρ'/4) (r/5)))
    (gap : ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo 0 ε, p+s • v.val ∉ E) :
    ∀ s ∈ Ioo 0 (min (ρ'/4) (r/5)), p+s • v.val ∉ E := by
  have pos : 0 < min (ρ'/4) (r/5) := lt_min (by positivity) (by positivity)
  apply gap_length_from_partner_frames (U := rulingExtremeTrace E p w.val) pos
    (rulingTrace_accumulates v perfect) _ _ gap
  · rintro ⟨ε,ep,empty⟩
    have hv : v.val ∈ ({v.val,w.val,-w.val} : Set (Space 3)) := by simp
    apply page_of_return (closed _ hv) (returns _ hv) (frames _ _ (Or.inl ⟨rfl,rfl⟩))
    exact ⟨ε,ep,disjoint_left.mpr fun {s} => empty s⟩
  · rintro ⟨ε,ep,left | right⟩
    · have hm : -w.val ∈ ({v.val,w.val,-w.val} : Set (Space 3)) := by simp
      apply page_of_return (closed _ hm) (returns _ hm) (frames _ _ (Or.inr ⟨Or.inr rfl,rfl⟩))
      refine ⟨ε,ep,disjoint_left.mpr ?_⟩
      intro s hs mem
      have before : -s ∈ Ioo (-ε) 0 := ⟨neg_lt_neg hs.2,neg_lt_zero.mpr hs.1⟩
      apply disjoint_left.mp left before
      simpa only [rulingExtremeTrace,mem_setOf_eq,smul_neg,neg_smul] using mem
    · have hw : w.val ∈ ({v.val,w.val,-w.val} : Set (Space 3)) := by simp
      exact page_of_return (closed _ hw) (returns _ hw) (frames _ _ (Or.inr ⟨Or.inl rfl,rfl⟩))
        ⟨ε,ep,right⟩


/-- A page in an orthonormal coordinate system for the given
functions and extreme set. The coordinate s measures signed arclength
in the specified partner direction. C is the domain on which the
partner lines are represented as graphs over x. -/
structure RulingPageCoordinates (F : Fin 3 → Space 3 → ℝ) (E : Set (Space 3)) (p d : Space 3)
    (h : ℝ) where
  axes : Space 3 ≃ₗᵢ[ℝ] Space 3
  axis : axes (xyz 1 0 0) = d
  C : Set (Space 3)
  contains_axis : ∀ s ∈ Ioo (-h) h, xyz s 0 0 ∈ C
  N : Set (Space 3)
  partner : Space 3 → GapPartnerLine
  axialDx : Space 3 → ℝ
  axialDy : Space 3 → ℝ
  geometry : GapLengthPage (fun i z => F i (p+axes z))
    (C ∩ (fun z => p+axes z) ⁻¹' E) N partner axialDx axialDy h

theorem RulingPageCoordinates.hasGapLengthPage {F E p d h} (P : RulingPageCoordinates F E p d h) :
    HasGapLengthPage (rulingExtremeTrace E p d) h := by
  refine ⟨_,_,_,_,_,_,P.geometry,?_⟩
  have line (s : ℝ) : P.axes (xyz s 0 0) = s • d := by
    have eq : xyz s 0 0 = s • xyz 1 0 0 := by dsimp [xyz]; module
    rw [eq,map_smul,P.axis]
  ext s
  change (s ∈ Ioo (-h) h ∧ xyz s 0 0 ∈ P.C ∧ p+P.axes (xyz s 0 0) ∈ E) ↔
    s ∈ Ioo (-h) h ∧ p+s • d ∈ E
  rw [line]
  exact ⟨fun hs => ⟨hs.1,hs.2.2⟩,fun hs => ⟨hs.1,P.contains_axis s hs.1,hs.2⟩⟩

/-- The gap-length bound in the original chart. Every page belongs to
the same triple F and the same extreme set E, via its displayed
Euclidean frame. Only two-sided gaps are used to request a frame. -/
theorem ruling_gap_length_in_chart {F : Fin 3 → Space 3 → ℝ} {E : Set (Space 3)} {p : Space 3}
    (v w : Sphere 3) {ρ' r ℓ : ℝ} (rhoPos : 0 < ρ') (radius : 0 < r)
    (perfect : p ∈ closure ((E ∩ range (fun t : ℝ => p+t • v.val)) \ {p}))
    (closed : ∀ d ∈ ({v.val,w.val,-w.val} : Set (Space 3)),
      IsClosed (Icc 0 ℓ ∩ rulingExtremeTrace E p d))
    (returns : ∀ d ∈ ({v.val,w.val,-w.val} : Set (Space 3)),
      (Ioo 0 ℓ ∩ rulingExtremeTrace E p d).Nonempty)
    (frames : ∀ d a : Space 3, ((d=v.val ∧ a=w.val) ∨ ((d=w.val ∨ d= -w.val) ∧ a=v.val)) →
      ∀ q ∈ Ioo 0 ℓ ∩ rulingExtremeTrace E p d, Disjoint (Ioo 0 q) (rulingExtremeTrace E p d) →
        Nonempty (RulingPageCoordinates F E p a (min (ρ'/4) (r/5))))
    (gap : ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo 0 ε, p+s • v.val ∉ E) :
    ∀ s ∈ Ioo 0 (min (ρ'/4) (r/5)), p+s • v.val ∉ E :=
  ruling_gap_length v w rhoPos radius perfect closed returns
    (fun d a kinds q hq miss => (frames d a kinds q hq miss).some.hasGapLengthPage) gap

end AFEquality.Parabolic
