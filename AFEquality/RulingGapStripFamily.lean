/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapStripFamilyIncidence
import AFEquality.RulingGapStripFamilyHeight

/-! Applying the pre-normalization grid at one
interior transverse parameter. No lower bound on the length of its
selected interval is required. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter RuledQuadric
open scoped Topology

def lineAffinity (R : ℝ) (F : Space 3 → ℝ) (x : Space 3) (v : Sphere 3) : Prop :=
  ∃ a b : ℝ, ∀ t, x+t • v.val ∈ ball 0 R → F (x+t • v.val)=a*t+b

/-- The strip-family conclusions for one family, before the coefficient
normalizations. The two maps are an affine line of base points and its
continuous family of directions. -/
structure DoubleChordStrip (R σ δ : ℝ) (E : Set (Space 3)) (F : Space 3 → ℝ)
    (w : Space 3) (d : Sphere 3) (v : ℝ → Sphere 3) (c : Fin 10 → ℝ) : Prop where
  polynomial_ne : c≠0
  parameter_injective : Function.Injective (fun t : ℝ => w+t • d.val)
  direction_continuous : ContinuousOn v (Ioo (-δ) δ)
  extreme : ∀ t ∈ Ioo (-δ) δ, w+t • d.val ∈ E ∩ ball 0 R
  affine : ∀ t ∈ Ioo (-δ) δ, lineAffinity R F (w+t • d.val) (v t)
  polynomial : ∀ t ∈ Ioo (-δ) δ, ∀ h : ℝ, affineQuadratic c ((w+t • d.val)+h • (v t).val)=0
  disjoint : ∀ t ∈ Ioo (-δ) δ, ∀ u ∈ Ioo (-δ) δ, t≠u →
    Disjoint {x | ∃ h : ℝ, x=(w+t • d.val)+h • (v t).val} {x | ∃ h : ℝ, x=(w+u • d.val)+h • (v u).val}
  side : ∀ t ∈ Ioo (-δ) δ, ∀ h : ℝ, (w+t • d.val)+h • (v t).val ∈ ball 0 R →
    0<σ*height ((w+t • d.val)+h • (v t).val)

/-- Select the family from any nonempty open interval of the original
square. The transverse parameter keeps the full original width `δ`.
The direction hypotheses distinguish the odd and double lines at
extreme points, and all quadric incidences are those of the quadric patch. -/
theorem double_chord_strip_from_incidence_square {R σ δ : ℝ} {E : Set (Space 3)}
    {U F : Space 3 → ℝ} (cu : ContinuousOn U (ball 0 R)) (cf : ContinuousOn F (ball 0 R))
    (flatU : ∀ p ∈ ball (0 : Space 3) R, height p=0 → ∀ d ∈ flatDirectionsOn (ball 0 R) U p, graphRulingDirection 0 p d)
    (flatF : ∀ p ∈ ball (0 : Space 3) R, height p=0 → ∀ d ∈ flatDirectionsOn (ball 0 R) F p, graphRulingDirection 1 p d)
    {y : Space 3} (inside : y ∈ ball (0 : Space 3) R) (positive : 0<σ*height y)
    (e : Sphere 3) (base : lineAffinity R F y e)
    (D : ℝ → Sphere 3) (V : ℝ → ℝ → Sphere 3)
    {J : Set ℝ} (params : (interior J).Nonempty) (M : Transformation)
    (anchors : ∀ s ∈ interior J, y+s • e.val ∈ ball (0 : Space 3) R)
    (stemFlat : ∀ s ∈ interior J, lineAffinity R U (y+s • e.val) (D s))
    (stemEq : ∀ s ∈ interior J, ∀ h : ℝ, splitForm (M ((y+s • e.val)+h • (D s).val,1))=0)
    (extreme : ∀ s ∈ interior J, ∀ t ∈ Ioo (-δ) δ, (y+s • e.val)+t • (D s).val ∈ E ∩ ball 0 R)
    (lines : ∀ s ∈ interior J, ContinuousOn (V s) (Ioo (-δ) δ))
    (distinct : ∀ s ∈ interior J, ∀ t ∈ Ioo (-δ) δ, (V s t).val ∉ ℝ ∙ (D s).val)
    (doubleFlat : ∀ s ∈ interior J, ∀ t ∈ Ioo (-δ) δ, lineAffinity R F ((y+s • e.val)+t • (D s).val) (V s t))
    (lineEq : ∀ s ∈ interior J, ∀ t ∈ Ioo (-δ) δ, ∀ h : ℝ, splitForm (M (((y+s • e.val)+t • (D s).val)+h • (V s t).val,1))=0) :
    ∃ s ∈ interior J, ∃ c : Fin 10 → ℝ, DoubleChordStrip R σ δ E F (y+s • e.val) (D s) (V s) c := by
  obtain ⟨s,sj⟩ := params
  obtain ⟨c,nz,equation⟩ := exists_affineQuadratic_of_splitForm M
  let w := y+s • e.val
  let d := (D s).val
  have nonzero : d≠0 := by intro z; have h := mem_sphere_zero_iff_norm.mp (D s).property; simp [show (D s).val=0 from z] at h
  have inj : Function.Injective (fun t : ℝ => w+t • d) := fun _ _ eq => smul_left_injective ℝ nonzero (add_left_cancel eq)
  have ws : 0<σ*height w := same_side_of_affine_chord cf 1 flatF inside positive e base s (anchors s sj)
  refine ⟨s,sj,c,nz,inj,lines s sj,extreme s sj,doubleFlat s sj,?_,?_,?_⟩
  · intro t ti h
    exact (equation _).trans (lineEq s sj t ti h)
  · intro t ti u ui tu
    let A := w+t • d
    let B := w+u • d
    have step : B-A=(u-t) • d := by dsimp [A,B]; module
    have avoid (r) (ri : r ∈ Ioo (-δ) δ) : (V s r).val ∉ ℝ ∙ (B-A) := by
      intro bad
      obtain ⟨a,ea⟩ := Submodule.mem_span_singleton.mp bad
      apply distinct s sj r ri
      exact Submodule.mem_span_singleton.mpr ⟨a*(u-t),by rwa [step,smul_smul] at ea⟩
    apply distinct_transverse_lines_disjoint M (a:=A) (b:=B) (fun eq => tu (inj eq)) (avoid _ ti) (avoid _ ui)
      _ (lineEq s sj t ti) (lineEq s sj u ui)
    intro h
    have onStem : A+h • (B-A)=w+(t+h*(u-t)) • d := by rw [step]; dsimp [A]; module
    exact onStem.symm ▸ stemEq s sj _
  · intro t ti h member
    have zi := (extreme s sj t ti).2
    have zs := same_side_of_affine_chord cu 0 flatU (anchors s sj) ws _ (stemFlat s sj) t zi
    exact same_side_of_affine_chord cf 1 flatF zi zs _ (doubleFlat s sj t ti) h member

end AFEquality.Parabolic
