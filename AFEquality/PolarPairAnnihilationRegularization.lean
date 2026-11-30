/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ConvexChartRegularization
import AFEquality.PolarPairAnnihilationWeak
import AFEquality.WallLeafHessian

/-! Smooth approximation in one chart slot, retaining the canonical stress
of the original local convex entry and uniform bounds on the window. -/

noncomputable section
namespace AFEquality.Extrusion.PolarPair
open Set Metric Filter MeasureTheory MixedChartWindow
open scoped ContDiff Topology
variable (W : MixedChartWindow 3) (i : Fin 4)

theorem stress_congr (F G : Fin 2 → W.Entry) (agree : ∀ j, EqOn (F j).val (G j).val W.region)
    (u v : Space 3) : W.mixedHessianTensor i F u v = W.mixedHessianTensor i G u v := by
  let q := W.quadraticPairMap u v
  obtain ⟨p,r,eq⟩ := q.property
  have mass (h : W.Entry) : W.mass i (Fin.cons h F) = W.mass i (Fin.cons h G) := by
    let P := W.representative i ∘ Fin.cons h F
    have forG : ∀ j, EqOn (chartFunction i (P j)) ((Fin.cons h G : Fin 3 → W.Entry) j).val W.region :=
      Fin.cases (W.representative_eq i h) fun j => (W.representative_eq i (F j)).trans (agree j)
    exact (W.mass_eq_restrict_of_representation i _ P (fun j => W.representative_eq i _)).trans
      (W.mass_eq_restrict_of_representation i _ P forG).symm
  change W.mixedOperator i F q = W.mixedOperator i G q
  rw [W.mixedOperator_rep i F q p r eq,W.mixedOperator_rep i G q p r eq]
  have eqS {μ ν : Measure (Space 3)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ = ν) :
      μ.toSignedMeasure = ν.toSignedMeasure := by subst ν; rfl
  rw [eqS (mass p),eqS (mass r)]

include i in
/-- A single globally convex representative agrees with the arbitrary
entry throughout the window. Its smooth approximations are bounded there
uniformly in the approximation index. -/
theorem exists_bounded_smooth_approx (g : W.Entry) :
    ∃ (g' : W.Entry) (G : ℕ → W.Entry) (M : ℝ), EqOn g'.val g.val W.region ∧
      (∀ n, ContDiff ℝ ∞ (G n).val) ∧
      TendstoLocallyUniformlyOn (fun n => (G n).val) g'.val atTop W.domain ∧
      ∀ n x, x ∈ W.region → ‖(G n).val x‖ ≤ M := by
  let u := chartFunction i (W.representative i g)
  have cv : ConvexOn ℝ univ u := convexOn_chartFunction i _
  let g' : W.Entry := ⟨u,cv.subset (subset_univ _) W.convex⟩
  obtain ⟨G,smooth,convex,approx⟩ := smooth_convex_locallyUniform u cv
  have unif := tendstoLocallyUniformly_iff_forall_isCompact.mp approx W.region W.compact
  obtain ⟨N,close⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp unif 1 one_pos)
  obtain ⟨C,bd⟩ := W.compact.exists_bound_of_continuousOn ((cv.continuousOn isOpen_univ).mono (subset_univ _))
  let P := fun n : ℕ => (⟨G (n+N),(convex _).subset (subset_univ _) W.convex⟩ : W.Entry)
  refine ⟨g',P,C+1,W.representative_eq i g,fun n => smooth _,?_,?_⟩
  · apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro ε ep x hx
    obtain ⟨U,near,e⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp
      (approx.tendstoLocallyUniformlyOn (s := W.domain)) ε ep x hx
    exact ⟨U,near,(tendsto_add_atTop_nat N).eventually e⟩
  · intro n x hx
    have t := close (n+N) (Nat.le_add_left _ _) x hx
    have tri := dist_triangle (0:ℝ) (u x) (G (n+N) x)
    simp only [dist_zero_left] at tri
    change ‖G (n+N) x‖ ≤ C+1
    linarith [bd x hx]

end AFEquality.Extrusion.PolarPair
