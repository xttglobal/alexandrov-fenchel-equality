/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NormalFormLocalPair
import AFEquality.RelativeBoundaryHull

/-! Recenter the three finite convex functions of a null ball
at any interior point while preserving all flat subspaces, extremality,
and the nullity of the chart mixed area measure. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module MeasureTheory Extrusion RuledQuadric
open scoped Topology

/-- The standing hypotheses on a null ball in an open domain, with arbitrary
base point. Extremality is supplied separately at each point where used. -/
structure GapNullBall (Ω : Set (Space 3)) (F : Fin 3 → Space 3 → ℝ) (a : Space 3)
    (R : ℝ) : Prop where
  positive : 0 < R
  open_domain : IsOpen Ω
  contains : closedBall a R ⊆ Ω
  convex : ∀ j, ConvexOn ℝ Ω (F j)
  nullity : mixedMongeAmpereMass Ω (ball a R) F = 0

/-- The affine flat subspace of an entry, in its original domain. -/
def gapFlatSpace (Ω : Set (Space 3)) (f : Space 3 → ℝ) (x : Space 3) :=
  Submodule.span ℝ (flatDirectionsOn Ω f x)

theorem gapFlatSpace_coe {Ω : Set (Space 3)} {f : Space 3 → ℝ} (ho : IsOpen Ω)
    (hf : ConvexOn ℝ Ω f) {x : Space 3} (hx : x ∈ Ω) :
    (gapFlatSpace Ω f x : Set (Space 3)) = flatDirectionsOn Ω f x := by
  obtain ⟨p,hp⟩ := subgradOn_nonempty ho hf hx
  rw [gapFlatSpace,flatDirectionsOn_eq_lineGerms hf hx hp,Submodule.span_eq]

/-- A single tuple of compact bodies represents all three functions
in the translated chart on the closed ball and has the same extreme set
and intrinsic flats in its interior. -/
structure GapCenteredChart (Ω : Set (Space 3)) (F : Fin 3 → Space 3 → ℝ)
    (x : Space 3) (r : ℝ) (i : Fin 4) where
  bodies : Fin 3 → Body 4
  agrees : ∀ j y, y ∈ closedBall 0 r → chartFunction i (bodies j) y = F j (x+y)
  flats : ∀ j y, y ∈ ball 0 r → symmetricFlatDirections (chartFunction i (bodies j)) y =
    flatDirectionsOn Ω (F j) (x+y)
  extremes : ∀ y ∈ ball 0 r, gnomonic i y ∈ extremeDirections bodies ↔ extremeOn Ω F (x+y)
  nullity : (mixedAreaMeasure bodies).toMeasure (gnomonic i '' ball 0 r) = 0

theorem GapNullBall.centered_chart {Ω F a R} (S : GapNullBall Ω F a R)
    (i : Fin 4) (x : Space 3) {r : ℝ} (hr : 0 < r) (fits : dist x a+r ≤ R) :
    Nonempty (GapCenteredChart Ω F x r i) := by
  choose C _ rep using fun j => exists_body_chart_eqOn i S.open_domain (isCompact_closedBall a R)
    S.contains (S.convex j) ⟨a,mem_closedBall_self S.positive.le⟩
  let D := ball a R
  let G (j : Fin 3) := chartFunction i (C j)
  let M := affineHomogeneous (AffineEquiv.constVAdd ℝ (Space 3) x)
  have translated (y : Space 3) : chart M y=x+y ∧ weight M y=1 := by
    simp [M,chart,weight]
  let B (j : Fin 3) := dualBody (normalMap i M) (C j)
  have hg j : ConvexOn ℝ univ (G j) := convexOn_chartFunction i _
  have sub : D ⊆ Ω := ball_subset_closedBall.trans S.contains
  have xdist (z : Space 3) : dist (x+z) a ≤ ‖z‖+dist x a := by
    simpa [dist_eq_norm] using dist_triangle (x+z) x a
  have interiorMap (y : Space 3) (hy : y ∈ ball (0 : Space 3) r) : x+y ∈ D :=
    (xdist y).trans_lt (by linarith [mem_ball_zero_iff.mp hy])
  have closedMap (y : Space 3) (hy : y ∈ closedBall (0 : Space 3) r) : x+y ∈ closedBall a R :=
    (xdist y).trans (by linarith [mem_closedBall_zero_iff.mp hy])
  have pos (y : Space 3) : y ∈ domain M := by
    change 0 < weight M y
    rw [(translated y).2]
    norm_num
  have heights (j : Fin 3) (y : Space 3) : chartFunction i (B j) y = G j (x+y) := by
    change chartFunction i (dualBody (normalMap i M) _) y = _
    rw [chartFunction_dualBody i M _ (pos y),perspective]
    simp [G,(translated y).1,(translated y).2]
  have original : mixedMongeAmpereMass univ D G = 0 := (mixedMass_eq_of_agree_near isOpen_univ
    S.open_domain isOpen_ball (subset_univ D) sub (Subset.rfl : D ⊆ D) G F hg S.convex
    convex_univ (S.convex 0).1 (fun j => (rep j).mono ball_subset_closedBall)).trans S.nullity
  have mass := chart_bodies_null i M C isOpen_ball isOpen_ball (fun y _ => pos y)
    (fun y hy => (translated y).1.symm ▸ interiorMap y hy) original
  have flat (j) (y : Space 3) (hy : y ∈ ball (0 : Space 3) r) :
      symmetricFlatDirections (chartFunction i (B j)) y = flatDirectionsOn Ω (F j) (x+y) := by
    have atX := local_flat_eq_of_agree isOpen_univ S.open_domain isOpen_ball (subset_univ D) sub
      (interiorMap y hy) (hg j) (S.convex j) ((rep j).mono ball_subset_closedBall)
    rw [flatDirectionsOn_univ] at atX
    rw [← atX]
    ext d
    simp only [symmetricFlatDirections,mem_setOf_eq,heights,add_assoc,add_sub_assoc]
  refine ⟨⟨B,fun j y hy => (heights j y).trans (rep j (closedMap y hy)),flat,?_,
    (mixed_chart_null_iff i B isOpen_ball).mp mass⟩⟩
  intro y hy
  rw [gnomonic_extreme_iff]
  have raw (I : Finset (Fin 3)) :
      symmetricFlatDirections (∑ j ∈ I, chartFunction i (B j)) y =
        flatDirectionsOn Ω (∑ j ∈ I,F j) (x+y) := by
    rw [← flatDirectionsOn_univ]
    ext d
    rw [flatDirectionsOn_sum isOpen_univ convex_univ (mem_univ y)
      (fun j => chartFunction i (B j)) (fun j => convexOn_chartFunction i _) I d,
      flatDirectionsOn_sum S.open_domain (S.convex 0).1 (sub (interiorMap y hy)) F S.convex I d]
    simp only [flatDirectionsOn_univ,flat _ y hy]
  exact ⟨fun ext I ne => raw I ▸ ext I ne, fun ext I ne => (raw I).symm ▸ ext I ne⟩

end AFEquality.Parabolic
