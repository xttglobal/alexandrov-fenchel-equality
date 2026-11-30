/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallLeafHessian
import Mathlib.Topology.Maps.Proper.Basic

/-! Restricted planar conjugates for the Hessian transport law. -/

noncomputable section
namespace AFEquality.ConjugateHessianDisintegration
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

/-- The closed transversal on which the supremum defining the conjugate is taken. -/
structure Slice (K : Set (Space 2)) where
  f : Space 2 → ℝ
  compact : IsCompact K
  nonempty : K.Nonempty
  continuous : ContinuousOn f K
  strict : StrictConvexOn ℝ K f

namespace Slice
variable {K : Set (Space 2)} (S : Slice K)

private theorem maximizer_exists (p : Space 2) :
    ∃ x ∈ K, IsMaxOn (fun y => ⟪p,y⟫ - S.f y) K x :=
  S.compact.exists_isMaxOn S.nonempty ((innerSL ℝ p).continuous.continuousOn.sub S.continuous)

/-- The unique maximizer of the conjugate variational formula. -/
def point (p : Space 2) : Space 2 := (S.maximizer_exists p).choose

theorem point_mem (p : Space 2) : S.point p ∈ K := (S.maximizer_exists p).choose_spec.1

theorem point_max (p : Space 2) : IsMaxOn (fun y => ⟪p,y⟫ - S.f y) K (S.point p) :=
  (S.maximizer_exists p).choose_spec.2

theorem point_eq_iff {x p : Space 2} (hx : x ∈ K) :
    S.point p = x ↔ innerSL ℝ p ∈ subgradOn K S.f x := by
  have same : IsMaxOn (fun y => ⟪p,y⟫ - S.f y) K x ↔ innerSL ℝ p ∈ subgradOn K S.f x := by
    constructor
    · intro h y hy
      have bound : ⟪p,y⟫ - S.f y ≤ ⟪p,x⟫ - S.f x := h hy
      simp only [innerSL_apply_apply,inner_sub_right]
      linarith
    · intro h y hy
      have bound := h y hy
      simp only [innerSL_apply_apply,inner_sub_right] at bound
      change ⟪p,y⟫ - S.f y ≤ ⟪p,x⟫ - S.f x
      linarith
  constructor
  · rintro rfl
    exact same.mp (S.point_max p)
  · intro h
    exact (((innerSL ℝ p).toLinearMap.concaveOn S.strict.1).sub_strictConvexOn S.strict).eq_of_isMaxOn
      (S.point_max p) (same.mpr h) (S.point_mem p) hx

/-- The supremum of the affine functions indexed by the closed transversal. -/
def conjugate (p : Space 2) : ℝ := ⟪p,S.point p⟫ - S.f (S.point p)

theorem le_conjugate {x : Space 2} (hx : x ∈ K) (p : Space 2) :
    ⟪p,x⟫ - S.f x ≤ S.conjugate p := S.point_max p hx

theorem continuous_point : Continuous S.point := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp S.compact
  let G : Set (Space 2 × K) := ⋂ y : K,
    {z | ⟪z.1,y.val⟫ - S.f y.val ≤ ⟪z.1,z.2.val⟫ - S.f z.2.val}
  have closed : IsClosed G := by
    apply isClosed_iInter
    intro y
    exact isClosed_le ((continuous_fst.inner continuous_const).sub continuous_const)
      ((continuous_fst.inner (continuous_subtype_val.comp continuous_snd)).sub
        (S.continuous.restrict.comp continuous_snd))
  have mem (p : Space 2) (x : K) : (p,x) ∈ G ↔ S.point p = x.val := by
    change (p,x) ∈ ⋂ y : K, _ ↔ _
    rw [mem_iInter]
    constructor
    · intro h
      exact (((innerSL ℝ p).toLinearMap.concaveOn S.strict.1).sub_strictConvexOn S.strict).eq_of_isMaxOn
        (S.point_max p) (fun y hy => h ⟨y,hy⟩) (S.point_mem p) x.property
    · intro h y
      change ⟪p,y.val⟫ - S.f y.val ≤ ⟪p,x.val⟫ - S.f x.val
      rw [← h]
      exact S.point_max p y.property
  apply continuous_iff_isClosed.mpr
  intro C hC
  have eq : S.point ⁻¹' C = Prod.fst '' (G ∩ (fun z : Space 2 × K => z.2.val) ⁻¹' C) := by
    ext p
    constructor
    · intro hp
      exact ⟨(p,⟨S.point p,S.point_mem p⟩),⟨(mem _ _).mpr rfl,hp⟩,rfl⟩
    · rintro ⟨⟨p,x⟩,⟨hx,hC'⟩,rfl⟩
      change S.point p ∈ C
      rw [(mem _ _).mp hx]
      exact hC'
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ (closed.inter (hC.preimage (continuous_subtype_val.comp continuous_snd)))

theorem supporting (p q : Space 2) :
    S.conjugate p + ⟪S.point p,q-p⟫ ≤ S.conjugate q := by
  have h := S.le_conjugate (S.point_mem p) q
  rw [inner_sub_right, real_inner_comm q (S.point p), real_inner_comm p (S.point p)]
  unfold conjugate at *
  linarith

theorem convex_conjugate : ConvexOn ℝ univ S.conjugate := by
  refine ⟨convex_univ,?_⟩
  intro p _ q _ a b ha hb hab
  let x := S.point (a • p+b • q)
  have hx : x ∈ K := S.point_mem _
  have hp := mul_le_mul_of_nonneg_left (S.le_conjugate hx p) ha
  have hq := mul_le_mul_of_nonneg_left (S.le_conjugate hx q) hb
  change ⟪a • p+b • q,x⟫ - S.f x ≤ a*S.conjugate p + b*S.conjugate q
  change a*(⟪p,x⟫-S.f x) ≤ _ at hp
  change b*(⟪q,x⟫-S.f x) ≤ _ at hq
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  nlinarith only [hp,hq,congrArg (fun t : ℝ => t*S.f x) hab]

theorem hasFDerivAt_conjugate (p : Space 2) :
    HasFDerivAt S.conjugate (innerSL ℝ (S.point p)) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have small : ∀ᶠ h : Space 2 in 𝓝 0, ‖S.point (p+h)-S.point p‖ < ε := by
    have c : Continuous fun h => ‖S.point (p+h)-S.point p‖ :=
      ((S.continuous_point.comp (continuous_const.add continuous_id)).sub continuous_const).norm
    exact c.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
  filter_upwards [small] with h hh
  have lo := S.supporting p (p+h)
  have hi := S.supporting (p+h) p
  simp only [add_sub_cancel_left] at lo
  rw [show p-(p+h) = -h by abel,inner_neg_right] at hi
  rw [innerSL_apply_apply,Real.norm_eq_abs,abs_of_nonneg (by linarith only [lo])]
  have bound := real_inner_le_norm (S.point (p+h)-S.point p) h
  rw [inner_sub_left] at bound
  linarith only [hi,bound,mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)]

theorem contDiff_conjugate : ContDiff ℝ 1 S.conjugate :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨fun p => innerSL ℝ (S.point p),
    (innerSL ℝ).continuous.comp S.continuous_point,S.hasFDerivAt_conjugate⟩

theorem subgrad_conjugate {p x : Space 2} :
    innerSL ℝ x ∈ subgradOn univ S.conjugate p ↔ x = S.point p := by
  constructor
  · intro h
    have loc := ((subgradOn_iff_min ..).mp h).isLocalMin (univ_mem : univ ∈ 𝓝 p)
    have eq := loc.hasFDerivAt_eq_zero ((S.hasFDerivAt_conjugate p).sub (innerSL ℝ x).hasFDerivAt)
    exact (InnerProductSpace.toDual ℝ (Space 2)).injective (sub_eq_zero.mp eq).symm
  · rintro rfl
    exact fun q _ => S.supporting p q

/-- Transport of the maximizing point from equality of the slice subgradients. -/
theorem point_transport (T : Slice K) {y : Space 2} (hy : y ∈ K) (w : Space 2) (s : ℝ)
    (inside : y+s • w ∈ K)
    (transport : subgradOn K S.f y = subgradOn K T.f (y+s • w))
    {p : Space 2} (label : S.point p = y) : T.point p = y+s • w :=
  (T.point_eq_iff inside).mpr (transport ▸ (S.point_eq_iff hy).mp label)

end Slice
end AFEquality.ConjugateHessianDisintegration
