/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MixedChartMeasure
import AFEquality.Consequences

/-! Reduction of the lower support inclusion to positivity of mixed
Monge–Ampère mass at extreme points of convex functions. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory Extrusion
open scoped Topology

/-- Orthogonal invariance of the extreme-direction rank test for arbitrary bodies. -/
theorem extreme_orthogonal {k n : ℕ} (R : Space n ≃ₗᵢ[ℝ] Space n) (C : Fin k → Body n) (u : Sphere n)
    (hu : u ∈ extremeDirections C) : Orthogonal.sphere R u ∈ extremeDirections (Orthogonal.body R ∘ C) := by
  intro I hn
  let K := ∑ i ∈ I, C i
  let f : Body n →+ Body n := ⟨⟨Orthogonal.body R,Orthogonal.body_zero R⟩,Orthogonal.body_add R⟩
  have eq : (∑ i ∈ I, (Orthogonal.body R ∘ C) i) = Orthogonal.body R K := (map_sum f C I).symm
  let T := Submodule.span ℝ (touchingCone K u.val)
  have img : R '' touchingCone K u.val = touchingCone (Orthogonal.body R K) (R u.val) := by
    ext x
    obtain ⟨y,rfl⟩ := R.surjective x
    rw [R.injective.mem_set_image,Orthogonal.touchingCone_body]
  have same := (Submodule.equivMapOfInjective R.toLinearEquiv.toLinearMap R.injective T).finrank_eq
  rw [show T.map R.toLinearEquiv.toLinearMap = Submodule.span ℝ
    (touchingCone (Orthogonal.body R K) (R u.val)) by
      rw [← img]
      exact Submodule.map_span R.toLinearEquiv.toLinearMap (touchingCone K u.val)] at same
  have a := T.finrank_add_finrank_orthogonal
  have b := (Submodule.span ℝ (touchingCone (Orthogonal.body R K) (R u.val))).finrank_add_finrank_orthogonal
  have bound : I.card ≤ Module.finrank ℝ Tᗮ := hu I hn
  rw [eq]
  change I.card ≤ Module.finrank ℝ (Submodule.span ℝ (touchingCone (Orthogonal.body R K) (R u.val)))ᗮ
  omega

/-- The analytic implication needed in the dimension-three chart. This version
asks only for positive mass in open neighborhoods of the extreme point. -/
def LocalMassLower (n : ℕ) : Prop :=
  ∀ (F : Fin n → Space n → ℝ), (∀ j, ConvexOn ℝ univ (F j)) →
    ∀ x ∈ functionExtremePoints F, ∀ r : ℝ, 0 < r →
      0 < mixedMongeAmpereMass univ (Metric.ball x r) F

theorem schneider_of_chart_mass_lower {m : ℕ} (C : Fin (m+1) → Body (m+2))
    (lower : ∀ (R : Space (m+2) ≃ₗᵢ[ℝ] Space (m+2)) (i : Fin (m+2)),
      let F (j : Fin (m+1)) := chartFunction i (Orthogonal.body R (C j))
      ∀ x ∈ functionExtremePoints F, ∀ r : ℝ, 0 < r →
        0 < mixedMongeAmpereMass univ (Metric.ball x r) F) : SchneiderFor C := by
  let μ := mixedAreaMeasure C
  have upper := upper_support_bodies C
  refine ⟨μ,mixedAreaMeasure_represents _,(upper.1.trans upper.2).antisymm ?_⟩
  apply closure_minimal _ Measure.isClosed_support
  intro u hu
  let i : Fin (m+2) := 0
  let v := -EuclideanSpace.single i (1 : ℝ)
  let R := Submodule.reflection (ℝ ∙ (u.val-v))ᗮ
  have huR : R u.val = v := by apply Submodule.reflection_sub; simp [v]
  let B := Orthogonal.body R ∘ C
  let w := Orthogonal.sphere R u
  have neg : w.val i < 0 := by change R u.val i < 0; rw [huR]; simp [v]
  let x := chartInverse i w
  have eq : gnomonic i x = w := gnomonic_chartInverse i w neg
  have extreme : x ∈ functionExtremePoints (fun j => chartFunction i (B j)) := by
    apply (gnomonic_extreme_iff i B x).mp
    rw [eq]
    exact extreme_orthogonal R C u hu
  have supp : w ∈ (mixedAreaMeasure B : Measure _).support := by
    rw [Measure.support_eq_forall_isOpen]
    intro U hw hU
    have hx : x ∈ gnomonic i ⁻¹' U := by change gnomonic i x ∈ U; rwa [eq]
    obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp (hU.preimage (continuous_gnomonic i)) x hx
    let D := Metric.ball x r
    have pos : 0 < mixedMongeAmpereMass univ D (fun j => chartFunction i (B j)) :=
      lower R i x extreme r hr
    rw [mixed_chart_measure_open i B Metric.isOpen_ball] at pos
    apply bot_lt_iff_ne_bot.mpr
    intro hz
    have null : (mixedAreaMeasure B : Measure _) (gnomonic i '' D) = 0 :=
      measure_mono_null (image_subset_iff.mpr sub) hz
    have hw₀ := withDensity_absolutelyContinuous (mixedAreaMeasure B : Measure _)
      (fun z => ((chartWeight i z : NNReal) : ENNReal)) null
    exact pos.ne' (congrArg ENNReal.toReal hw₀)
  have transf := (mixedAreaMeasure_represents B).unique (Orthogonal.area_body R (mixedAreaMeasure_represents C))
  apply (Orthogonal.mem_support_map R _ u).mp
  rwa [← transf]

theorem schneider_of_local_mass_lower {m : ℕ} (lower : LocalMassLower (m+1))
    (C : Fin (m+1) → Body (m+2)) : SchneiderFor C :=
  schneider_of_chart_mass_lower C (fun R i => lower _ (fun j => convexOn_chartFunction i (Orthogonal.body R (C j))))

end AFEquality
