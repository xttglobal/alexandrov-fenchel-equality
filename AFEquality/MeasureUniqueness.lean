/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Statements
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Differences of support functions determine finite Borel measures on the sphere. -/

noncomputable section

namespace AFEquality

open Set MeasureTheory
open scoped RealInnerProductSpace

variable {n : ℕ}

def hullPair (K L : Body n) : Body n where
  carrier := closure (convexHull ℝ ((K : Set (Space n)) ∪ L))
  convex' := (convex_convexHull _ _).closure
  isCompact' := isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(totallyBounded_convexHull _ (K.isCompact.union L.isCompact).totallyBounded).closure,
      isClosed_closure.isComplete⟩
  nonempty' := (K.nonempty.mono subset_union_left).convexHull.closure

theorem h_hullPair (K L : Body n) (u : Space n) :
    h (hullPair K L) u = max (h K u) (h L u) := by
  let l := innerSL ℝ u
  let t := max (h K u) (h L u)
  have hsub : (K : Set (Space n)) ∪ L ⊆ {x | l x ≤ t} := by
    rintro x (hx | hx)
    · exact (le_support K l hx).trans (le_max_left ..)
    · exact (le_support L l hx).trans (le_max_right ..)
  apply le_antisymm
  · apply (support_le _ _).2
    exact closure_minimal (convexHull_min hsub (convex_halfSpace_le l.toLinearMap.isLinear _))
      (isClosed_le l.continuous continuous_const)
  · have hinc : (K : Set (Space n)) ∪ L ⊆ hullPair K L :=
      (subset_convexHull ℝ _).trans subset_closure
    exact max_le ((support_le _ _).2 fun x hx => le_support _ l (hinc (Or.inl hx)))
      ((support_le _ _).2 fun x hx => le_support _ l (hinc (Or.inr hx)))

/-- The space called 𝒟, restricted to the unit sphere. -/
def supportDifferences (n : ℕ) : Set C(Sphere n, ℝ) :=
  {f | ∃ K L : Body n, f = sphereSupport K - sphereSupport L}

private theorem neg_mem_diff {f : C(Sphere n, ℝ)} (hf : f ∈ supportDifferences n) :
    -f ∈ supportDifferences n := by
  obtain ⟨K,L,rfl⟩ := hf
  exact ⟨L, K, neg_sub ..⟩

private theorem sphereSupport_hullPair (K L : Body n) :
    sphereSupport (hullPair K L) = sphereSupport K ⊔ sphereSupport L :=
  ContinuousMap.ext fun u => h_hullPair K L u

private theorem sphereSupport_add (K L : Body n) :
    sphereSupport (K + L) = sphereSupport K + sphereSupport L :=
  ContinuousMap.ext fun u => h_add K L u

private theorem max_diff (a b c d : ℝ) : max (a-b) (c-d) = max (a+d) (c+b) - (b+d) := by
  by_cases e : a-b ≤ c-d
  · rw [max_eq_right e, max_eq_right (by linarith : a+d ≤ c+b)]
    ring
  · rw [max_eq_left (le_of_not_ge e), max_eq_left (by linarith : c+b ≤ a+d)]
    ring

private theorem sup_mem_diff {f g : C(Sphere n, ℝ)}
    (hf : f ∈ supportDifferences n) (hg : g ∈ supportDifferences n) :
    f ⊔ g ∈ supportDifferences n := by
  obtain ⟨A,B,rfl⟩ := hf
  obtain ⟨C,D,rfl⟩ := hg
  refine ⟨hullPair (A+D) (C+B), B+D, ?_⟩
  rw [sphereSupport_hullPair, sphereSupport_add, sphereSupport_add, sphereSupport_add]
  exact ContinuousMap.ext fun u =>
    max_diff (sphereSupport A u) (sphereSupport B u) (sphereSupport C u) (sphereSupport D u)

private theorem affine_mem_diff (w : Space n) (c : ℝ) :
    ∃ f ∈ supportDifferences n, ∀ u, f u = ⟪(u : Space n), w⟫ + c := by
  let K := pointBody w + max c 0 • ballBody n
  let L := max (-c) 0 • ballBody n
  refine ⟨sphereSupport K - sphereSupport L, ⟨K,L,rfl⟩, ?_⟩
  intro u
  change h K u - h L u = _
  simp only [K, L, h_add, h_point, h_smul (le_max_right _ _), h_unitBall, mul_one]
  grind

private theorem supportDifferences_separate : (supportDifferences n).SeparatesPointsStrongly := by
  intro v x y
  by_cases e : x = y
  · subst y
    obtain ⟨f,hf,hval⟩ := affine_mem_diff (0 : Space n) (v x)
    exact ⟨f, hf, by simp [hval], by simp [hval]⟩
  let w : Space n := x.val - y.val
  have hw : w ≠ 0 := sub_ne_zero.mpr (fun hxy => e (Subtype.ext hxy))
  have d : ⟪x.val, w⟫ - ⟪y.val, w⟫ ≠ 0 := by
    rw [← inner_sub_left]
    exact (real_inner_self_pos.mpr hw).ne'
  let a := (v x - v y) / (⟪x.val, w⟫ - ⟪y.val, w⟫)
  obtain ⟨f,hf,hval⟩ := affine_mem_diff (a • w) (v x - a * ⟪x.val, w⟫)
  refine ⟨f, hf, ?_, ?_⟩
  · simp only [hval, real_inner_smul_right]
    ring
  · simp only [hval, real_inner_smul_right, a]
    field_simp
    ring

theorem dense_supportDifferences (n : ℕ) : Dense (supportDifferences n) := by
  apply dense_iff_closure_eq.mpr
  apply ContinuousMap.sublattice_closure_eq_top
  · exact ⟨_, 0, 0, rfl⟩
  · intro f hf g hg
    simpa only [neg_sup, neg_neg] using neg_mem_diff (sup_mem_diff (neg_mem_diff hf) (neg_mem_diff hg))
  · exact fun _ hf _ hg => sup_mem_diff hf hg
  · exact supportDifferences_separate

theorem continuous_sphere_integral (μ : Measure (Sphere n)) [IsFiniteMeasure μ] :
    Continuous (fun f : C(Sphere n, ℝ) => ∫ u, f u ∂μ) := by
  have h := (MeasureTheory.continuous_integral (μ := μ) (G := ℝ)).comp
    (ContinuousMap.toLp (E := ℝ) 1 μ ℝ).continuous
  exact h.congr fun f => integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) μ f)

/-- All support-function integrals together determine the measure, also for zero mass. -/
theorem measure_ext_support {μ ν : Measure (Sphere n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (heq : ∀ K : Body n, ∫ u, sphereSupport K u ∂μ = ∫ u, sphereSupport K u ∂ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hd : EqOn (fun g : C(Sphere n, ℝ) => ∫ u, g u ∂μ)
      (fun g : C(Sphere n, ℝ) => ∫ u, g u ∂ν) (supportDifferences n) := by
    rintro _ ⟨K, L, rfl⟩
    simp only [ContinuousMap.sub_apply]
    rw [integral_sub, integral_sub, heq, heq] <;>
      exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  exact hd.closure (continuous_sphere_integral μ) (continuous_sphere_integral ν)
    ((dense_supportDifferences n) f.toContinuousMap)


theorem IsMixedAreaMeasure.unique {m : ℕ} {C : Fin m → Body (m+1)} {μ ν : Measure (Sphere (m+1))}
    (hμ : IsMixedAreaMeasure C μ) (hν : IsMixedAreaMeasure C ν) : μ = ν := by
  letI := hμ.1
  letI := hν.1
  exact measure_ext_support fun K => (hμ.2 K).trans (hν.2 K).symm

end AFEquality
