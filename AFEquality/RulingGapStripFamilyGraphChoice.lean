/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapStripFamilyLimit

/-! Normalize the projective strip equations and select one
coherent uniformly small graph on the fixed compact rectangle. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology

private theorem scale_quadric (a : ℝ) (c : Fin 10 → ℝ) (z : Space 3) :
    affineQuadratic (a • c) z=a*affineQuadratic c z := by dsimp [affineQuadratic]; ring

/-- Chord convergence and coverage produce nonzero limiting ordinary
coefficients, with their vanishing proved on the specified open patch. -/
theorem normalize_quadrics_of_chord_cover {R : ℝ} {I J : Set ℝ}
    (C : ℕ → Fin 10 → ℝ) (poly : ∀ n, C n ≠ 0)
    (X : ℕ → ℝ → Space 3) (V : ℕ → ℝ → Sphere 3) (inside : ∀ n, ∀ t ∈ I, X n t ∈ ball (0 : Space 3) R)
    (onQuadric : ∀ n, ∀ t ∈ I, ∀ x ∈ ballLineChord R (X n t) (V n t), affineQuadratic (C n) x=0)
    (coverage : ∀ᶠ n in atTop, J ⊆ (fun t => X n t 1) '' I)
    (converge : ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ t ∈ I, hausdorffDist
      (ballLineChord R (X n t) (V n t)) (horizontalRulingChord R (X n t 1)) < ε) :
    ∃ (k : ℕ → ℕ) (q : Fin 10 → ℝ), StrictMono k ∧ q≠0 ∧
      Tendsto (fun n => ‖C (k n)‖⁻¹ • C (k n)) atTop (𝓝 q) ∧
      ∀ s t : ℝ, t ∈ J → gridPoint s t ∈ ball (0 : Space 3) R → affineQuadratic q (gridPoint s t)=0 := by
  let A (n) := ‖C n‖⁻¹ • C n
  have unit (n) : A n ∈ sphere 0 1 := by
    apply mem_sphere_zero_iff_norm.mpr
    have pos := norm_pos_iff.mpr (poly n)
    rw [show A n=‖C n‖⁻¹ • C n from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
  obtain ⟨q,qu,k,mk,cv⟩ := (isCompact_sphere (0 : Fin 10 → ℝ) 1).tendsto_subseq unit
  refine ⟨k,q,mk,fun h => by simpa [h] using mem_sphere_zero_iff_norm.mp qu,cv,?_⟩
  apply limit_quadric_vanishes_on_covered_rulings (I:=I) cv (X ∘ k) (V ∘ k) (fun n => inside _)
    _ (mk.tendsto_atTop coverage) (fun ε pos => mk.tendsto_atTop (converge ε pos))
  intro n t ti z member
  change affineQuadratic (‖C (k n)‖⁻¹ • C (k n)) z=0
  rw [scale_quadric,onQuadric _ _ ti _ member,mul_zero]

/-- A single tail of the quadrics has continuous roots that converge
uniformly to zero. Uniqueness identifies the root selected at tolerance
one with the roots at all smaller tolerances. -/
theorem uniform_strip_roots_of_coefficient_limit {K : Set (ℝ×ℝ)} (compact : IsCompact K)
    {C : ℕ → Fin 10 → ℝ} {q : Fin 10 → ℝ} (cv : Tendsto C atTop (𝓝 q)) (nonzero : q≠0)
    {u v l h : ℝ} (uv : u<v) (lh : l<h) (vanish : ∀ s ∈ Ioo u v, ∀ t ∈ Ioo l h, affineQuadratic q (gridPoint s t)=0)
    {H : ℝ} (hH : 0<H) :
    ∃ (N : ℕ) (η : ℕ → (ℝ×ℝ) → ℝ), (∀ n, ContinuousOn (η n) K) ∧
      TendstoUniformlyOn η (fun _ => 0) atTop K ∧
      ∀ n z, z∈K → η n z ∈ Ioo (-H) H ∧ ∀ θ ∈ Icc (-H) H,
        affineQuadratic (C (N+n)) (xyz z.1 z.2 (z.1*z.2+θ))=0 ↔ θ=η n z := by
  classical
  have small (ε) (pos : 0<ε) := continuous_strip_graphs_of_coefficient_limit compact cv nonzero uv lh vanish hH pos
  obtain ⟨N,late⟩ := eventually_atTop.mp (small 1 zero_lt_one)
  have available (n : ℕ) := late (N+n) (Nat.le_add_right _ _)
  choose f spec using available
  let η (n : ℕ) (z : ℝ×ℝ) := if hz : z∈K then f n ⟨z,hz⟩ else 0
  have eq (n) (z : K) : η n z.val=f n z := by simp [η,z.property]
  refine ⟨N,η,?_,?_,?_⟩
  · intro n
    apply continuousOn_iff_continuous_restrict.mpr
    exact (f n).continuous.congr (fun z => (eq n z).symm)
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε pos
    obtain ⟨j,tail⟩ := eventually_atTop.mp (small ε pos)
    filter_upwards [eventually_ge_atTop j] with n hn z zk
    obtain ⟨g,gh⟩ := tail (N+n) (hn.trans (Nat.le_add_left _ _))
    let point : K := ⟨z,zk⟩
    have original := spec n point
    have selected := gh point
    have gi : g point ∈ Icc (-H) H := ⟨selected.2.1.1.le,selected.2.1.2.le⟩
    have root := (selected.2.2 (g point) gi).mpr rfl
    have same := (original.2.2 _ gi).mp root
    change dist (0:ℝ) (η n point.val)<ε
    rw [eq,← same,Real.dist_eq,zero_sub,abs_neg]
    exact selected.1
  · intro n z zk
    have h := spec n (⟨z,zk⟩ : K)
    have e : η n z = f n ⟨z,zk⟩ := eq n ⟨z,zk⟩
    rw [e]
    exact h.2

end AFEquality.Parabolic
