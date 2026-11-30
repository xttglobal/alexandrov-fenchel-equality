/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallCutReframe
import AFEquality.WallCutCommon
import AFEquality.WallCutContact

/-! Edge secants on a ball centered on a common chord. -/

noncomputable section
namespace AFEquality.Extrusion.WallCut
open Set Metric Filter MeasureTheory WallLeaf MixedChartWindow WallEdge
open scoped Topology RealInnerProductSpace

/-- Secants on the coordinate seam of an edge window. -/
def EdgeSecants (U : Space 2 → ℝ) (P : Set (Space 2)) : Prop :=
  ∀ a b z : ℝ, (∀ s ∈ Icc a b, point s 0 ∈ P) → z ∈ Icc a b →
    (b-a)*(U (point z 0)-U (point a 0)) = (z-a)*(U (point b 0)-U (point a 0))

private theorem planarVessel_div_frame (W : MixedChartWindow 3) (g u : W.Entry)
    {F : Set (Space 2)} (mF : MeasurableSet F) (e : Space 2 ≃ᵃⁱ[ℝ] Space 2)
    {D : Set (Space 3)} (od : IsOpen D) (div : ColumnDivergenceFree D (vessel W g u F))
    {P : Set (Space 2)} (inc : P ⊆ e ⁻¹' (plane ⁻¹' D)) :
    ColumnDivergenceFree P (fun v w => rotateStress e (planarVessel W g u F) v w) := by
  have d : ColumnDivergenceFree (plane ⁻¹' D) (fun a b => planarVessel W g u F a b) :=
    planar_divergence od (vessel W g u F) (fun v w => vessel_carried W g u mF (axis v) (axis w)) div
  exact fun f hf cf sf i => divergence_frame e (planarVessel W g u F) d f hf cf (sf.trans inc) i

private theorem framed_secants (A : MixedChartWindow 2) (f : A.Entry) {r : ℝ}
    (region : ball 0 r ⊆ interior A.region) (T : Stress 2)
    (sym : ∀ v w, T v w = T w v) (div : ColumnDivergenceFree (ball 0 r) T)
    {k : ℝ} (pos : k ≠ 0)
    (absent : ∀ j, ((T (axis j) (axis 1)).restrict lower).restrict (ball 0 r) = 0)
    (leaf : ∀ j, ((T (axis j) (axis 1)).restrict upper).restrict (ball 0 r) =
      k • (((cofactor (planarHessian A 0 f)) 1 j).restrict upper).restrict (ball 0 r)) :
    EdgeSecants f.val (ball 0 r) := by
  have cv : ConvexOn ℝ (ball 0 r) f.val :=
    f.property.subset (region.trans (interior_subset.trans A.subset)) (convex_ball 0 r)
  have dh : IsHessianOn (planarHessian A 0 f) f.val (ball 0 r) := fun i j ζ hζ =>
    planarHessian_distribution A 0 f i j ζ ⟨hζ.1,hζ.2.1,hζ.2.2.trans region⟩
  exact fun _ _ _ sub hz => common_chord_secant (P:=ball 0 r) isOpen_ball T sym div dh cv pos absent leaf sub hz

/-- The common chord is flattened only after reducing the ambient
vessel to its tangent block. The restricted potential is pulled back by
that same isometry. -/
theorem physical_common_secants (W : MixedChartWindow 3) (hit : (plane ⁻¹' W.region).Nonempty)
    (g u : W.Entry) (G : Kink W g) {F : Set (Space 2)} (mF : MeasurableSet F)
    {c n : Space 2} (unit : ‖n‖=1) (side : ∀ z ∈ F, ⟪n,z⟫ ≤ ⟪n,c⟫)
    {D : Set (Space 3)} (od : IsOpen D) (inside : D ⊆ interior W.region)
    (div : ColumnDivergenceFree D (vessel W g u F))
    {r : ℝ} (within : plane '' (chordFrame c n '' ball 0 r) ⊆ D)
    (fill : ∀ x ∈ ball 0 r ∩ upper, chordFrame c n x ∈ F)
    (kink : ∀ x ∈ ball 0 r ∩ upper, {p | innerSL ℝ p ∈ subgradOn W.domain g.val (plane (chordFrame c n x))} =
       (fun t : ℝ => G.q+t • normal) '' Icc 0 (G.k:ℝ)) :
    EdgeSecants (fun x => u.val (plane (chordFrame c n x))) (ball 0 r) := by
  let e := chordFrame c n
  let V := sectionWindow W hit
  let U := sectionEntry W hit u
  let A := frameWindow V e
  let f := frameEntry V e U
  let T := rotateStress e (planarVessel W g u F)
  let H := planarHessian A 0 f
  let P : Set (Space 2) := ball 0 r
  have loc : P ⊆ e ⁻¹' (plane ⁻¹' D) := image_subset_iff.mp (image_subset_iff.mp within)
  have region : P ⊆ interior A.region := interior_maximal
    (fun x hx => show plane (e x) ∈ W.region from interior_subset (inside (loc hx))) isOpen_ball
  have eq := common_chord_measures W hit g u G.q G.k mF unit side
    (O:=P) isOpen_ball.measurableSet (within.trans inside) fill kink
  have sym (a b : Space 2) : T a b = T b a := congrArg (fun μ : SignedMeasure (Space 2) => μ.map e.symm)
    (planarVessel_symm W g u F (e.linearIsometryEquiv a) (e.linearIsometryEquiv b))
  exact framed_secants A f region (fun v w => T v w) sym
    (planarVessel_div_frame W g u mF e od div loc)
    (div_ne_zero (NNReal.coe_ne_zero.mpr G.positive.ne') (by norm_num : (6:ℝ)≠0)) eq.1 eq.2

/-- The pullback of the wall stress on a locally flat edge agrees with
the canonical closed-half-plane cut on every Borel subset of the ball. -/
theorem cut_on_ball (V : MixedChartWindow 2) (U : V.Entry) {L : Set (Space 2)}
    (mL : MeasurableSet L) (e : Space 2 ≃ᵃⁱ[ℝ] Space 2) {r : ℝ}
    {J : Set (Space 2)} (mj : MeasurableSet J) (picture : ∀ x ∈ ball 0 r, e x ∈ L ↔ x ∈ J) (v w : Space 2) :
    ((rotateStress e (cutCofactor V U L) v w).restrict (ball 0 r)) =
      (2:ℝ) • ((((frameWindow V e).mixedHessianTensor 0 (fun _ => frameEntry V e U) v w).restrict
        J).restrict (ball 0 r)) := by
  rw [rotated_cofactor _ _ mL]
  change ((2:ℝ) • ((_ : SignedMeasure (Space 2)).restrict (e ⁻¹' L))).restrict (ball 0 r) = _
  rw [VectorMeasure.restrict_smul,VectorMeasure.restrict_restrict _ isOpen_ball.measurableSet
    (mL.preimage e.continuous.measurable),VectorMeasure.restrict_restrict _ isOpen_ball.measurableSet mj]
  congr 2
  ext x
  exact and_congr_right (fun hx => picture x hx)

end AFEquality.Extrusion.WallCut
