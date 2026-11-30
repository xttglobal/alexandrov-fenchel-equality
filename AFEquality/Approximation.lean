/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MeasureUniqueness
import AFEquality.Continuity
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Maps.Proper.Basic

/-! Reduction of mixed area measure existence to the facet formula on polytopes. -/

noncomputable section

namespace AFEquality

open Set Metric MeasureTheory
open scoped Topology RealInnerProductSpace NNReal

variable {n m : ℕ}

/-- Convex hulls of finite point sets. The body type already enforces nonemptiness. -/
def IsPolytope (P : Body n) : Prop :=
  ∃ t : Set (Space n), t.Finite ∧ (P : Set (Space n)) = convexHull ℝ t

theorem dense_polytopes (n : ℕ) : Dense {P : Body n | IsPolytope P} := by
  rw [Metric.dense_iff]
  intro K ε hε
  obtain ⟨t, htK, ht, hnet⟩ := finite_approx_of_totallyBounded K.isCompact.totallyBounded
    (ε/2) (by positivity)
  have cover (x : Space n) (hx : x ∈ K) : ∃ y ∈ t, dist x y < ε/2 := by
    simpa only [mem_iUnion, exists_prop, mem_ball] using hnet hx
  obtain ⟨x,hx⟩ := K.nonempty
  obtain ⟨y,hy,-⟩ := cover x hx
  let P : Body n := ⟨convexHull ℝ t, convex_convexHull _ _, ht.isCompact_convexHull ℝ,
    ⟨y, subset_convexHull ℝ t hy⟩⟩
  refine ⟨P, ?_, ⟨t, ht, rfl⟩⟩
  change dist P K < ε
  rw [dist_comm]
  apply lt_of_le_of_lt (b := ε/2) _ (by linarith)
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · intro x hx
    obtain ⟨y, hy, hdist⟩ := cover x hx
    exact ⟨y, subset_convexHull ℝ t hy, hdist.le⟩
  · intro y hy
    exact ⟨y, convexHull_min htK K.convex hy, by rw [dist_self]; positivity⟩

private theorem support_sub_le_dist (K L : Body n) (u : Sphere n) :
    h K u - h L u ≤ dist K L := by
  obtain ⟨x,hx,hmax⟩ := support_attained K (innerSL ℝ u.val)
  obtain ⟨y,hy,hnear⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty x
  have hd := infDist_le_hausdorffDist_of_mem hx (ConvexBody.hausdorffEDist_ne_top (K := K) (L := L))
  have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hinner := real_inner_le_norm u.val (x-y)
  rw [hu, one_mul, inner_sub_right] at hinner
  change ⟪u.val, x⟫ = h K u at hmax
  have hle : ⟪u.val, y⟫ ≤ h L u := le_support L (innerSL ℝ u.val) hy
  rw [hnear, dist_eq_norm, ConvexBody.hausdorffDist_coe] at hd
  linarith

theorem lipschitz_sphereSupport (n : ℕ) : LipschitzWith 1 (sphereSupport (n := n)) := by
  apply LipschitzWith.of_dist_le_mul
  intro K L
  rw [NNReal.coe_one, one_mul, ContinuousMap.dist_le dist_nonneg]
  intro u
  rw [Real.dist_eq, abs_le]
  have h₁ := support_sub_le_dist K L u
  have h₂ := support_sub_le_dist L K u
  rw [dist_comm L K] at h₂
  change -(dist K L) ≤ h K u - h L u ∧ h K u - h L u ≤ dist K L
  constructor <;> linarith

def areaValue (K : Body (m+1)) (C : Fin m → Body (m+1)) :=
  ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons K C)

theorem continuous_areaValue (K : Body (m+1)) : Continuous (areaValue K) := by
  apply continuous_const.mul
  apply (continuous_mixedVolume _).comp
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_const
  · exact continuous_apply j

theorem continuous_areaValue_body (C : Fin m → Body (m+1)) :
    Continuous (fun K => areaValue K C) := by
  apply continuous_const.mul
  apply (continuous_mixedVolume _).comp
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_id
  · exact continuous_const

/-- It suffices to verify the mixed area identity using polytopal test bodies. -/
theorem isMixedAreaMeasure_of_polytope_tests {C : Fin m → Body (m+1)}
    (μ : FiniteMeasure (Sphere (m+1))) (hpoly : ∀ P : Body (m+1), IsPolytope P →
      ∫ u, sphereSupport P u ∂μ = ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons P C)) :
    IsMixedAreaMeasure C μ := by
  refine ⟨inferInstance, fun K => ?_⟩
  have he : EqOn (fun P : Body (m+1) => ∫ u, sphereSupport P u ∂μ) (fun P => areaValue P C)
      {P | IsPolytope P} := fun _ hp => hpoly _ hp
  exact he.closure ((continuous_sphere_integral (μ : Measure (Sphere (m+1)))).comp (lipschitz_sphereSupport (m+1)).continuous)
    (continuous_areaValue_body C) ((dense_polytopes _) K)

theorem closed_represented_bounded_in (R : ℝ≥0) (F : Set (FiniteMeasure (Sphere (m+1))))
    (hF : IsClosed F) :
    IsClosed {C : Fin m → Body (m+1) | ∃ μ : FiniteMeasure (Sphere (m+1)),
      μ.mass ≤ R ∧ μ ∈ F ∧ IsMixedAreaMeasure C μ} := by
  let S := {μ : FiniteMeasure (Sphere (m+1)) | μ.mass ≤ R}
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_setOf_finiteMeasure_le_of_compactSpace _ R)
  let T := {p : (Fin m → Body (m+1)) × S | ∀ K : Body (m+1),
    ∫ u, sphereSupport K u ∂(p.2.val) = areaValue K p.1}
  have hT : IsClosed T := by
    change IsClosed {p : (Fin m → Body (m+1)) × S | ∀ K, _}
    simp only [setOf_forall]
    exact isClosed_iInter fun K => isClosed_eq
      ((FiniteMeasure.continuous_integral_continuousMap (sphereSupport K)).comp
        (continuous_subtype_val.comp continuous_snd))
      ((continuous_areaValue K).comp continuous_fst)
  have hImage := isClosedMap_fst_of_compactSpace _ (hT.inter
    (hF.preimage (continuous_subtype_val.comp continuous_snd)))
  convert hImage using 1
  ext C
  constructor
  · rintro ⟨μ,hR,hμF,hμ⟩
    exact ⟨(C,⟨μ,hR⟩), ⟨hμ.2,hμF⟩, rfl⟩
  · rintro ⟨⟨C,μ⟩,⟨hp,hF⟩,rfl⟩
    exact ⟨μ.val,μ.property,hF,inferInstance,hp⟩

private theorem closed_represented_bounded (R : ℝ≥0) :
    IsClosed {C : Fin m → Body (m+1) | ∃ μ : FiniteMeasure (Sphere (m+1)),
      μ.mass ≤ R ∧ IsMixedAreaMeasure C μ} := by
  simpa using closed_represented_bounded_in (m := m) R univ isClosed_univ

theorem mass_eq_ball_area {D : Fin m → Body (m+1)} {μ : FiniteMeasure (Sphere (m+1))}
    (hμ : IsMixedAreaMeasure D μ) : (μ.mass : ℝ) = areaValue (ballBody _) D := by
  have mass := hμ.2 (ballBody _)
  have hb : sphereSupport (ballBody (m+1)) = (1 : C(Sphere (m+1), ℝ)) :=
    ContinuousMap.ext fun u => h_unitBall u
  simp only [hb,ContinuousMap.one_apply,integral_const,smul_eq_mul,mul_one] at mass
  rw [← ENNReal.coe_toReal,FiniteMeasure.ennreal_mass]
  exact mass

/-- Existence of the representing measure on a dense set of reference tuples implies
existence and uniqueness for every tuple. -/
theorem existsUnique_area_of_dense_references (P : Set (Fin m → Body (m+1))) (denseP : Dense P)
    (hp : ∀ D ∈ P, ∃ μ : FiniteMeasure (Sphere (m+1)), IsMixedAreaMeasure D μ)
    (C : Fin m → Body (m+1)) : ∃! μ : Measure (Sphere (m+1)), IsMixedAreaMeasure C μ := by
  let R : ℝ≥0 := ⟨|areaValue (ballBody _) C|+1, by positivity⟩
  let U := {D : Fin m → Body (m+1) | areaValue (ballBody _) D < R}
  have hU : IsOpen U := isOpen_lt (continuous_areaValue _) continuous_const
  have hC : C ∈ U := by
    change areaValue _ C < |areaValue _ C|+1
    linarith [le_abs_self (areaValue (ballBody _) C)]
  have hin : P ∩ U ⊆ {D : Fin m → Body (m+1) | ∃ μ : FiniteMeasure (Sphere (m+1)),
      μ.mass ≤ R ∧ IsMixedAreaMeasure D μ} := by
    rintro D ⟨hD, hDU⟩
    obtain ⟨μ,H⟩ := hp D hD
    refine ⟨μ, ?_, H⟩
    exact_mod_cast ((mass_eq_ball_area H).trans_le (le_of_lt hDU) : (μ.mass : ℝ) ≤ (R : ℝ))
  obtain ⟨μ, -, hμ⟩ := closure_minimal hin (closed_represented_bounded R)
    (hU.closure_inter ⟨denseP C, hC⟩)
  exact ⟨μ,hμ,fun _ hν => hν.unique hμ⟩

/-- Arbitrary-body existence follows once the polytopal facet measure satisfies the
integral formula on polytopal tests. The conclusion includes uniqueness. -/
theorem existsUnique_area_of_polytope_formula
    (hp : ∀ C : Fin m → Body (m+1), (∀ i, IsPolytope (C i)) →
      ∃ μ : FiniteMeasure (Sphere (m+1)), ∀ P : Body (m+1), IsPolytope P →
        ∫ u, sphereSupport P u ∂μ = ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons P C))
    (C : Fin m → Body (m+1)) : ∃! μ : Measure (Sphere (m+1)), IsMixedAreaMeasure C μ := by
  let P := Set.univ.pi (fun _ : Fin m => {K : Body (m+1) | IsPolytope K})
  apply existsUnique_area_of_dense_references P (dense_pi _ (fun _ _ => dense_polytopes _)) _ C
  intro D hD
  obtain ⟨μ,hμ⟩ := hp D fun i => hD i trivial
  exact ⟨μ,isMixedAreaMeasure_of_polytope_tests μ hμ⟩

end AFEquality
