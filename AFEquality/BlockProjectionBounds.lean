/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BlockProjection
import AFEquality.CriticalSupportSpan
import AFEquality.BlaschkeSelection
import AFEquality.WeakContinuity
import Mathlib.Topology.Order.LiminfLimsup

/-! Uniform bounds for normalized composite bodies in the continuity argument. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory Filter Metric
open scoped Topology Pointwise
variable {q m d : ℕ}

private theorem ball_diagonal_spans :
    spanningSpherical (mixedAreaMeasure (fun _ : Fin (m+1) => ballBody (m+2)) : Measure (Sphere (m+2))) := by
  apply critical_area_support_spans
  intro I hn
  let U := ballBody (m+2)
  have h0 : (0 : Space (m+2)) ∈ interior (U : Set (Space (m+2))) :=
    (isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall) (mem_ball_self zero_lt_one)
  have top := U.convex.interior_nonempty_iff_affineSpan_eq_top.mp ⟨0,h0⟩
  let V : Submodule ℝ (Space (m+2)) := (affineSpan ℝ (U : Set (Space (m+2)))).direction
  change I.card+1 ≤ Module.finrank ℝ (I.sup (fun _ => V) : Submodule ℝ (Space (m+2)))
  dsimp only [V]
  rw [Finset.sup_const hn,top,AffineSubspace.direction_top,finrank_top,finrank_euclideanSpace,Fintype.card_fin]
  have le := I.card_le_univ
  simp only [Fintype.card_fin] at le
  omega

theorem block_area_tendsto (S : Submodule ℝ (Space (q+d+1))) (s : Module.finrank ℝ S = d+1)
    {B : Fin q → Body (q+d+1)} {Bs : ℕ → Fin q → Body (q+d+1)} (hb : Tendsto Bs atTop (𝓝 B))
    (T : Fin d → Body (d+1)) :
    Tendsto (fun j => mixedAreaMeasure (Fin.append (Bs j) (includeBody S s ∘ T))) atTop
      (𝓝 (mixedAreaMeasure (Fin.append B (includeBody S s ∘ T)))) := by
  apply ((continuous_mixedArea_family mixedAreaMeasure mixedAreaMeasure_represents).tendsto _).comp
  apply tendsto_pi_nhds.mpr
  intro i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simpa only [Fin.append_left] using tendsto_pi_nhds.mp hb k
  · simp only [Fin.append_right]; exact tendsto_const_nhds

private theorem centered_composite (S : Submodule ℝ (Space (q+d+1))) (s : Module.finrank ℝ S = d+1)
    (c : Module.finrank ℝ Sᗮ = q) (B : Fin q → Body (q+d+1)) {γ : ℝ} (hg : 0 < γ) (K : Body (q+d+1)) :
    ∃ U : Body (d+1), (0 : Space (d+1)) ∈ U ∧ ∀ A : Fin d → Body (d+1),
      supportMean (mixedAreaMeasure A) U = ((q+d).factorial:ℝ) / ((d.factorial:ℝ)*γ) *
        supportMean (mixedAreaMeasure (Fin.append B (includeBody S s ∘ A))) K := by
  obtain ⟨Q,hQ,_⟩ := composite_body S s c B K
  obtain ⟨y,hy⟩ := Q.nonempty
  let U := γ⁻¹ • (Q+pointBody (-y))
  have mem : (0 : Space (d+1)) ∈ Q+pointBody (-y) := ⟨y,hy,-y,rfl,add_neg_cancel y⟩
  refine ⟨U,⟨0,mem,smul_zero _⟩,fun A => ?_⟩
  rw [show supportMean (mixedAreaMeasure A) U = γ⁻¹ * supportMean (mixedAreaMeasure A) Q from
    (supportMean_scale _ _ (inv_pos.mpr hg).le).trans (by rw [supportMean_translate _ (mixedArea_centered A)])]
  unfold supportMean
  rw [(mixedAreaMeasure_represents A).2,(mixedAreaMeasure_represents _).2]
  have e := hQ A
  simp only [Nat.factorial_succ,Nat.cast_mul] at e
  field_simp [hg.ne',Nat.factorial_ne_zero]
  linear_combination -e

/-- Bodies uniformly bounded in a fixed ball admit origin-containing, uniformly bounded
normalized composite representatives, even while the exterior tuple varies. -/
theorem bounded_composite_representatives (S : Submodule ℝ (Space (q+(m+1)+1)))
    (s : Module.finrank ℝ S = m+2) (c : Module.finrank ℝ Sᗮ = q)
    {Bs : ℕ → Fin q → Body (q+(m+1)+1)} {B : Fin q → Body (q+(m+1)+1)} (hb : Tendsto Bs atTop (𝓝 B))
    {g : ℕ → ℝ} {γ : ℝ} (gs : ∀ j, 0 < g j) (hg : 0 < γ) (gc : Tendsto g atTop (𝓝 γ))
    (K : ℕ → Body (q+(m+1)+1)) (H : Body (q+(m+1)+1)) (contained : ∀ j, K j ≤ H) :
    ∃ (U : ℕ → Body (m+2)) (R : ℝ), ∀ j, (0 : Space (m+2)) ∈ U j ∧
      (U j : Set (Space (m+2))) ⊆ closedBall 0 R ∧ ∀ T : Fin (m+1) → Body (m+2),
        supportMean (mixedAreaMeasure T) (U j) =
          ((q+(m+1)).factorial:ℝ) / (((m+1).factorial:ℝ)*g j) *
          supportMean (mixedAreaMeasure (Fin.append (Bs j) (includeBody S s ∘ T))) (K j) := by
  let T₀ := fun _ : Fin (m+1) => ballBody (m+2)
  let κ := (mixedAreaMeasure T₀ : Measure (Sphere (m+2)))
  choose U hu test using fun j => centered_composite S s c (Bs j) (gs j) (K j)
  obtain ⟨b,bp,coerc⟩ := supportMean_coercive κ (mixedArea_centered T₀) ball_diagonal_spans
  let α := fun t : ℝ => ((q+(m+1)).factorial:ℝ) / (((m+1).factorial:ℝ)*t)
  let M := fun Z : Fin q → Body (q+(m+1)+1) => mixedAreaMeasure (Fin.append Z (includeBody S s ∘ T₀))
  have scalar : Tendsto (fun j => α (g j)) atTop (𝓝 (α γ)) :=
    tendsto_const_nhds.div (tendsto_const_nhds.mul gc) (mul_ne_zero (by positivity) hg.ne')
  have mean : Tendsto (fun j => supportMean (M (Bs j)) H) atTop (𝓝 (supportMean (M B) H)) :=
    ((FiniteMeasure.continuous_integral_continuousMap (sphereSupport H)).tendsto _).comp (block_area_tendsto S s hb T₀)
  obtain ⟨V,bound⟩ := (scalar.mul mean).bddAbove_range
  refine ⟨U,V/b,fun j => ⟨hu j,?_,test j⟩⟩
  intro x hx
  rw [mem_closedBall_zero_iff,le_div_iff₀ bp,mul_comm]
  have mono : supportMean (M (Bs j)) (K j) ≤ supportMean (M (Bs j)) H := by
    have hi (P : Body (q+(m+1)+1)) : Integrable (sphereSupport P) (M (Bs j) : Measure (Sphere (q+(m+1)+1))) :=
      (sphereSupport P).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact integral_mono (hi _) (hi _) (fun u => (support_le _ _).mpr fun y hy =>
      le_support _ (innerSL ℝ u.val) (contained j hy))
  have ap : 0 ≤ α (g j) := div_nonneg (by positivity) (mul_nonneg (by positivity) (gs j).le)
  exact (coerc (U j) (hu j) x hx).trans ((test j T₀).le.trans
    ((mul_le_mul_of_nonneg_left mono ap).trans (bound (mem_range_self j))))

end AFEquality.SubspaceProduct
