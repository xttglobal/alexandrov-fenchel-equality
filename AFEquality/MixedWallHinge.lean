/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MixedWallComparison

/-! The full closed-flat lower bound for a kink leaf. At the boundary the
subgradient can be larger than its interior segment. The hinge minorant
gives a measure inequality there for every rank-one tensor test. -/

noncomputable section
namespace AFEquality.Extrusion.WallLeaf
open Set MeasureTheory MixedChartWindow
open scoped Topology RealInnerProductSpace NNReal ENNReal

def supportingHinge {n : ℕ} (q v : Space n) (k b : ℝ) (x : Space n) :=
  max (⟪q,x⟫+b) (⟪q+k • v,x⟫+b)

theorem convex_supportingHinge {n : ℕ} (q v : Space n) (k b : ℝ) :
    ConvexOn ℝ univ (supportingHinge q v k b) :=
  (((innerSL ℝ q).toLinearMap.convexOn convex_univ).add_const b).sup
    (((innerSL ℝ (q+k • v)).toLinearMap.convexOn convex_univ).add_const b)

theorem supportingHinge_at {n : ℕ} {q v x : Space n} {k b : ℝ} (onPlane : ⟪v,x⟫=0) :
    supportingHinge q v k b x = ⟪q,x⟫+b := by
  simp [supportingHinge,inner_add_left,real_inner_smul_left,onPlane]

theorem supportingHinge_fiber {n : ℕ} {Ω : Set (Space n)} (op : IsOpen Ω) (cv : Convex ℝ Ω)
    {x q v : Space n} (unit : ‖v‖=1) (inside : x ∈ Ω) (onPlane : ⟪v,x⟫=0) {k b : ℝ} (hk : 0 ≤ k) :
    {p | innerSL ℝ p ∈ subgradOn Ω (supportingHinge q v k b) x} =
      (fun t : ℝ => q+t • v) '' Icc 0 k := by
  let H := supportingHinge q v k b
  have full := convex_supportingHinge q v k b
  have same := subgradOn_eq_of_eventuallyEq isOpen_univ op full (full.subset (subset_univ _) cv)
    (mem_univ x) inside (Filter.EventuallyEq.rfl : H =ᶠ[𝓝 x] H)
  rw [← same]
  have val : H x=⟪q,x⟫+b := supportingHinge_at onPlane
  have vv : ⟪v,v⟫=1 := inner_self_eq_one_of_norm_eq_one unit
  have atDir (d : Space n) : H (x+d)=⟪q,x⟫+b+⟪q,d⟫+max 0 (k*⟪v,d⟫) := by
    simp only [H,supportingHinge,inner_add_right,inner_add_left,real_inner_smul_left,onPlane,mul_zero,add_zero]
    rcases le_total 0 (k*⟪v,d⟫) with s | s
    · rw [max_eq_right (by linarith),max_eq_right s]; ring
    · rw [max_eq_left (by linarith),max_eq_left s]; ring
  have support (p : Space n) : innerSL ℝ p ∈ subgradOn univ H x ↔
      ∀ d, ⟪p-q,d⟫ ≤ max 0 (k*⟪v,d⟫) := by
    constructor
    · intro h d
      have bound := h (x+d) trivial
      change H x+⟪p,x+d-x⟫ ≤ H (x+d) at bound
      rw [atDir,val,add_sub_cancel_left] at bound
      rw [inner_sub_left]; linarith
    · intro h z _
      have bound := h (z-x)
      rw [inner_sub_left] at bound
      have shift : x+(z-x)=z := by abel
      change H x+⟪p,z-x⟫ ≤ H z
      have formula := atDir (z-x)
      rw [shift] at formula
      rw [formula,val]; linarith
  ext p
  change (innerSL ℝ p ∈ subgradOn univ H x) ↔ _
  rw [support]
  constructor
  · intro bound
    let t := ⟪p-q,v⟫
    have low := bound (-v)
    have high := bound v
    simp only [inner_neg_right,vv,mul_neg,mul_one,max_eq_left (neg_nonpos.mpr hk)] at low
    rw [vv,mul_one,max_eq_right hk] at high
    let d := p-q-t • v
    have orth : ⟪v,d⟫=0 := by
      change ⟪v,(p-q)-t • v⟫=0
      rw [inner_sub_right,real_inner_smul_right,vv,mul_one,sub_eq_zero]
      exact real_inner_comm (p-q) v
    have z := bound d
    simp only [orth,mul_zero,max_self] at z
    have nval : ‖d‖^2=0 := by
      have eq := real_inner_self_eq_norm_sq d
      nth_rw 1 [show d=p-q-t • v from rfl] at eq
      rw [inner_sub_left,real_inner_smul_left,orth,mul_zero,sub_zero] at eq
      nlinarith [sq_nonneg ‖d‖]
    have dz : d=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp nval)
    refine ⟨t,⟨by dsimp [t]; linarith,high⟩,?_⟩
    change p-q-t • v=0 at dz
    calc
      q+t • v = q+(p-q) := by rw [sub_eq_zero.mp dz]
      _ = p := by abel
  · rintro ⟨t,⟨lo,hi⟩,rfl⟩ d
    rw [add_sub_cancel_left,real_inner_smul_left]
    rcases le_total 0 ⟪v,d⟫ with hp | hn
    · exact (mul_le_mul_of_nonneg_right hi hp).trans (le_max_right ..)
    · exact (mul_nonpos_of_nonneg_of_nonpos lo hn).trans (le_max_left ..)

/-- The two supporting planes at any single interior point generate a hinge
minorant on the entire original convexity domain. -/
theorem hinge_minorant {n : ℕ} {Ω : Set (Space n)} {f : Space n → ℝ}
    {x q v : Space n} {k : ℝ} (onPlane : ⟪v,x⟫=0)
    (first : innerSL ℝ q ∈ subgradOn Ω f x)
    (last : innerSL ℝ (q+k • v) ∈ subgradOn Ω f x) :
    ∀ z ∈ Ω, supportingHinge q v k (f x-⟪q,x⟫) z ≤ f z := by
  intro z hz
  have lo := first z hz
  have hi := last z hz
  change _+⟪q,z-x⟫ ≤ _ at lo
  change _+⟪q+k • v,z-x⟫ ≤ _ at hi
  have vv : ⟪q+k • v,x⟫=⟪q,x⟫ := by simp [inner_add_left,real_inner_smul_left,onPlane]
  rw [inner_sub_right] at lo
  rw [inner_sub_right,vv] at hi
  apply max_le <;> linarith

/-- The two endpoint supports bound the mixed mass from below on the
closed kink leaf, for arbitrary convex partners. -/
theorem closed_leaf_mass_lower (W : MixedChartWindow 3) (V : MixedChartWindow 2)
    (g : W.Entry) (F : Fin 2 → W.Entry) (f : Fin 2 → V.Entry) (q : Space 3) (k : ℝ≥0)
    (window : plane '' V.region ⊆ W.region) (slice : ∀ j, EqOn ((F j).val ∘ plane) (f j).val V.region)
    {x : Space 2} (first : innerSL ℝ q ∈ subgradOn W.domain g.val (plane x))
    (last : innerSL ℝ (q+(k:ℝ) • normal) ∈ subgradOn W.domain g.val (plane x))
    {E : Set (Space 2)} (me : MeasurableSet E) (inc : E ⊆ interior V.region)
    (inside : plane '' E ⊆ interior W.region)
    (contact : ∀ z ∈ E, innerSL ℝ q ∈ subgradOn W.domain g.val (plane z))
    (xdom : plane x ∈ W.domain) :
    (k / 3 : ℝ≥0) • V.mass 0 f E ≤ W.mass 0 (Fin.cons g F) (plane '' E) := by
  let b := g.val (plane x)-⟪q,plane x⟫
  let H : W.Entry := ⟨supportingHinge q normal k b,
    (convex_supportingHinge q normal k b).subset (subset_univ _) W.convex⟩
  have perp (z : Space 2) : ⟪normal,plane z⟫=0 := by
    simp [normal,plane,EuclideanSpace.inner_single_left,insertZero]
  have below := hinge_minorant (perp x) first last
  have touch : EqOn H.val g.val (plane '' E) := by
    rintro _ ⟨z,hz,rfl⟩
    have eq := Parabolic.contact_intercept
      (show plane z ∈ Parabolic.contactSet W.domain g.val (innerSL ℝ q) from
        ⟨W.subset (interior_subset (inside (mem_image_of_mem _ hz))),contact z hz⟩)
      (show plane x ∈ Parabolic.contactSet W.domain g.val (innerSL ℝ q) from ⟨xdom,first⟩)
    change g.val (plane z)-⟪q,plane z⟫=g.val (plane x)-⟪q,plane x⟫ at eq
    change supportingHinge q normal k b (plane z)=_
    rw [supportingHinge_at (perp z)]; dsimp [b]; linarith
  have id := one_leaf_mass W V H F f q k window slice me inc inside
    (fun z hz => supportingHinge_fiber W.isOpen W.convex
      (by simp [normal,EuclideanSpace.norm_single]) (W.subset (interior_subset (inside (mem_image_of_mem _ hz))))
      (perp z) k.coe_nonneg)
  rw [← id]
  exact W.mass_minorant_on_contact 0 F g H below
    (plane_embedding.measurableEmbedding.measurableSet_image.mpr me) inside touch

/-- Every rank-one coefficient of the ambient mixed Hessian dominates
the projected coefficient up to and including the boundary of the flat. -/
theorem closed_leaf_lower (W : MixedChartWindow 3) (V : MixedChartWindow 2)
    (g u : W.Entry) (U : V.Entry) (q : Space 3) (k : ℝ≥0)
    (window : plane '' V.region ⊆ W.region) (slice : EqOn (u.val ∘ plane) U.val V.region)
    {x : Space 2} (first : innerSL ℝ q ∈ subgradOn W.domain g.val (plane x))
    (last : innerSL ℝ (q+(k:ℝ) • normal) ∈ subgradOn W.domain g.val (plane x))
    {E : Set (Space 2)} (me : MeasurableSet E) (inc : E ⊆ interior V.region)
    (inside : plane '' E ⊆ interior W.region)
    (contact : ∀ z ∈ E, innerSL ℝ q ∈ subgradOn W.domain g.val (plane z))
    (xdom : plane x ∈ W.domain) (v : Space 3) :
    ((k:ℝ)/3)*V.mixedHessianTensor 0 (fun _ => U) (projection v) (projection v) E ≤
      W.mixedHessianTensor 0 (Fin.cons g (fun _ => u)) v v (plane '' E) := by
  have quad : EqOn ((W.rankOneQuadratic v).val ∘ plane) (V.rankOneQuadratic (projection v)).val V.region := by
    intro y _
    change ⟪plane y,v⟫^2/2=⟪y,projection v⟫^2/2
    rw [inner_insertZero]
  have h := closed_leaf_mass_lower W V g (Fin.cons (W.rankOneQuadratic v) (fun _ => u))
    (Fin.cons (V.rankOneQuadratic (projection v)) (fun _ => U)) q k window
    (fun j => Fin.cases quad (fun _ => slice) j) first last me inc inside contact xdom
  have mE := plane_embedding.measurableEmbedding.measurableSet_image.mpr me
  rw [V.mixedHessianTensor_diagonal,W.mixedHessianTensor_diagonal,
    Measure.toSignedMeasure_apply_measurable me,Measure.toSignedMeasure_apply_measurable mE,
    mass_swap W 0 _ g]
  have finite : ((k / 3 : ℝ≥0) • V.mass 0 (Fin.cons (V.rankOneQuadratic (projection v)) (fun _ => U)) E) ≠ ∞ := by
    exact ne_top_of_le_ne_top (measure_ne_top _ _) h
  have le := (ENNReal.toReal_le_toReal finite (measure_ne_top _ _)).mpr h
  simpa [ENNReal.smul_def,smul_eq_mul,Measure.real] using le

end AFEquality.Extrusion.WallLeaf
