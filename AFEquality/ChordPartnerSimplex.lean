/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PartnerSimplices

/-! The partner simplex on the ruling of a null extreme triple.
At each point on that ruling and every admissible radius, the partner's
flat contains a simplex reaching the prescribed sphere in the comparison
support. -/

noncomputable section
namespace AFEquality.Extrusion
open Set Metric MeasureTheory Module Parabolic

theorem null_chord_partner_simplex (i : Fin 4) (K L J : Body 4) {R : ℝ} (hR : 0<R)
    (ext : gnomonic i 0 ∈ extremeDirections (![K,L,J] : Fin 3 → Body 4))
    (zero : (mixedAreaMeasure (![K,L,J] : Fin 3 → Body 4)).toMeasure (gnomonic i '' ball 0 R)=0) :
    let T := Submodule.span ℝ (symmetricFlatDirections (chartFunction i K) 0)
    let μ := (mixedAreaMeasure (![ballBody _,K,J] : Fin 3 → Body 4)).toMeasure
    let f := chartFunction i L
    ∀ x ∈ T, x ∈ ball 0 R →
      gnomonic i x ∈ μ.support ∧
      1 ≤ finrank ℝ (Submodule.span ℝ (symmetricFlatDirections f x)) ∧
      finrank ℝ (Submodule.span ℝ (symmetricFlatDirections f x)) ≤ 2 ∧
      ∀ s : ℝ, 0<s → s ≤ R-‖x‖ →
        ∃ k : ℕ, 2 ≤ k ∧ k ≤ 4 ∧ ∃ v : Fin k → Space 3, AffineIndependent ℝ v ∧
          (∀ j, v j ∈ sphere x s ∩ gnomonic i ⁻¹' μ.support) ∧
          x ∈ intrinsicInterior ℝ (convexHull ℝ (range v)) ∧
          ∀ p : Space 3 →L[ℝ] ℝ, ∀ hp : p ∈ subgradOn univ f x, convexHull ℝ (range v) ⊆
            flatFace (contactSet univ f p) (convex_contactSet (convexOn_chartFunction i L) p) x ⟨trivial,hp⟩ := by
  intro T μ f
  obtain ⟨U,rank,along⟩ := null_extreme_flat_chord i K (![L,J] : Fin 2 → Body 4) hR ext zero
  have base := (along 0 U.zero_mem (mem_ball_self hR)).2.2
  have eq : T=U := by dsimp only [T]; rw [base,Submodule.span_eq]
  have swap : (mixedAreaMeasure (![K,L,J] : Fin 3 → Body 4)).toMeasure =
      (mixedAreaMeasure (![L,K,J] : Fin 3 → Body 4)).toMeasure := area_cons_swap (![J] : Fin 1 → Body 4) K L
  rw [swap] at zero
  intro x hx inside
  have atX := along x (eq ▸ hx) inside
  have one : finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (chartFunction i K) x)) ≤ 1 := by
    rw [atX.2.2,Submodule.span_eq,rank]
  obtain ⟨mem,_,lo,hi⟩ := partner_boundary_at_chord i K L J inside zero atX.1 one
  refine ⟨mem,lo,hi,?_⟩
  intro s hs fits
  have sub : ball x s ⊆ ball 0 R := by
    intro y hy
    have bound := dist_triangle y x 0
    simp only [dist_zero_right] at bound
    exact mem_ball_zero_iff.mpr (bound.trans_lt (by linarith [show dist y x<s from hy]))
  have other := flat_rank_lt_at_mixed_support i (![ballBody _,L,J] : Fin 3 → Body 4) atX.1 2
  obtain ⟨_,k,size,bound,v,ind,vertices,rel,all,_⟩ := partner_simplex_on_chart_sphere i L (![K,J] : Fin 2 → Body 4)
    x x (mem_ball_self hs) (measure_mono_null (image_mono sub) zero) one (Nat.le_of_lt_succ other)
  exact ⟨k,size,bound,v,ind,vertices,rel,fun p hp => simplex_subset_flatFace (convexOn_chartFunction i L) rel (all p hp)⟩

end AFEquality.Extrusion
