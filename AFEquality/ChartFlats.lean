/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GnomonicChart
import AFEquality.DimensionLift

/-! Symmetric affine directions of a support function and its affine chart. -/

noncomputable section
namespace AFEquality
open Set
open scoped RealInnerProductSpace

private theorem midpoint_support_eq_iff {n : ℕ} (K : Body n) (u w : Space n) :
    h K (u+w)+h K (u-w) = 2*h K u ↔
      u+w ∈ faceNormalCone K u ∧ u-w ∈ faceNormalCone K u := by
  constructor
  · intro e
    have both (z : Space n) (hz : z ∈ exposedFace K u) :
        ⟪u+w,z⟫ = h K (u+w) ∧ ⟪u-w,z⟫ = h K (u-w) := by
      have l : ⟪u+w,z⟫ ≤ h K (u+w) := le_support K (innerSL ℝ _) hz.1
      have r : ⟪u-w,z⟫ ≤ h K (u-w) := le_support K (innerSL ℝ _) hz.1
      rw [inner_add_left,hz.2] at l ⊢
      rw [inner_sub_left,hz.2] at r ⊢
      constructor <;> linarith
    exact ⟨fun z hz => ⟨hz.1,(both z hz).1⟩,fun z hz => ⟨hz.1,(both z hz).2⟩⟩
  · rintro ⟨hp,hm⟩
    obtain ⟨z,hz⟩ := exposedFace_nonempty K u
    rw [← (hp hz).2,← (hm hz).2,inner_add_left,inner_sub_left,hz.2]
    ring

/-- The directions in which the support function is affine on a segment centered
at the normal are precisely the span of the touching cone. -/
theorem symmetricFlatDirections_support {n : ℕ} (K : Body n) (u : Space n) :
    symmetricFlatDirections (h K) u = (Submodule.span ℝ (touchingCone K u) : Set (Space n)) := by
  ext w
  let D := normalPointed K u
  have hu : u ∈ D := (Subset.rfl : exposedFace K u ⊆ exposedFace K u)
  rw [SetLike.mem_coe,mem_span_touchingCone_iff]
  constructor
  · rintro ⟨s,hs,e⟩
    obtain ⟨hp,hm⟩ := (midpoint_support_eq_iff K u (s • w)).mp e
    refine ⟨s⁻¹,(inv_pos.mpr hs).le,?_,?_⟩
    · change s⁻¹ • u+w ∈ D
      simpa only [smul_add,smul_smul,inv_mul_cancel₀ hs.ne',one_smul] using
        D.smul_mem (inv_pos.mpr hs).le (show u+s • w ∈ D from hp)
    · change s⁻¹ • u-w ∈ D
      simpa only [smul_sub,smul_smul,inv_mul_cancel₀ hs.ne',one_smul] using
        D.smul_mem (inv_pos.mpr hs).le (show u-s • w ∈ D from hm)
  · rintro ⟨t,ht,hp,hm⟩
    let a := t+1
    have ha : 0 < a := by dsimp [a]; linarith
    have p' : a • u+w ∈ D := by
      convert D.add_mem (show t • u+w ∈ D from hp) hu using 1
      dsimp [a]; module
    have m' : a • u-w ∈ D := by
      convert D.add_mem (show t • u-w ∈ D from hm) hu using 1
      dsimp [a]; module
    refine ⟨a⁻¹,inv_pos.mpr ha,(midpoint_support_eq_iff K u _).mpr ⟨?_,?_⟩⟩
    · change u+a⁻¹ • w ∈ D
      simpa only [smul_add,smul_smul,inv_mul_cancel₀ ha.ne',one_smul] using D.smul_mem (inv_pos.mpr ha).le p'
    · change u-a⁻¹ • w ∈ D
      simpa only [smul_sub,smul_smul,inv_mul_cancel₀ ha.ne',one_smul] using D.smul_mem (inv_pos.mpr ha).le m'

namespace Extrusion

theorem chart_flat_iff {n : ℕ} (i : Fin (n+1)) (K : Body (n+1)) (x d : Space n) :
    d ∈ symmetricFlatDirections (chartFunction i K) x ↔
      insertZero i d ∈ Submodule.span ℝ (touchingCone K (chartVector i x)) := by
  change _ ↔ insertZero i d ∈ (Submodule.span ℝ (touchingCone K (chartVector i x)) : Set _)
  rw [← symmetricFlatDirections_support]
  have plus (s : ℝ) : chartVector i (x+s • d) = chartVector i x+s • insertZero i d := by
    simp only [chartVector,map_add,map_smul]; abel
  have minus (s : ℝ) : chartVector i (x-s • d) = chartVector i x-s • insertZero i d := by
    simp only [chartVector,map_sub,map_smul]; abel
  simp only [symmetricFlatDirections,mem_setOf_eq,chartFunction,plus,minus]

/-- Direction-space form of the touching-cone dimension count. The dimension
gained in passing to the normal cone comes from its radial direction, whose
coordinate `i` is nonzero. -/
theorem chart_flat_finrank {n : ℕ} (i : Fin (n+1)) (K : Body (n+1)) (x : Space n) :
    Module.finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (chartFunction i K) x)) + 1 =
      Module.finrank ℝ (Submodule.span ℝ (touchingCone K (chartVector i x))) := by
  let u := chartVector i x
  let T := Submodule.span ℝ (touchingCone K u)
  let A := T.comap (insertZero i)
  let B := A.map (insertZero i)
  have e : symmetricFlatDirections (chartFunction i K) x = (A : Set _) := Set.ext (chart_flat_iff i K x)
  rw [e,Submodule.span_eq]
  have iu : u i = -1 := by simp [u,chartVector,insertZero]
  have un : u ≠ 0 := by intro h; rw [h] at iu; norm_num at iu
  have hu : u ∈ T := Submodule.subset_span (mem_touchingCone K u)
  have eq : B ⊔ (ℝ ∙ u) = T := by
    apply le_antisymm (sup_le (Submodule.map_comap_le _ _) ((Submodule.span_singleton_le_iff_mem u T).mpr hu))
    intro w hw
    let z := w+w i • u
    have hz : z i = 0 := by simp [z,iu]
    have iz := insert_drop_of_zero i z hz
    have hzT : insertZero i (dropCoordinate i z) ∈ T := by
      rw [iz]
      exact T.add_mem hw (T.smul_mem (w i) hu)
    have wz : z ∈ B := ⟨dropCoordinate i z,hzT,iz⟩
    exact Submodule.mem_sup.mpr ⟨z,wz,(-w i) • u,Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,by dsimp [z]; module⟩
  have dis : Disjoint B (ℝ ∙ u) := by
    apply Submodule.disjoint_def.mpr
    rintro w ⟨v,_,hv⟩ hw
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hw
    have H := congrArg (fun z : Space (n+1) => z i) (ha.trans hv.symm)
    have a0 : a = 0 := by simpa [iu,insertZero] using H
    simpa only [← ha,a0,zero_smul]
  have inj : Function.Injective (insertZero i) := fun a b h => by
    simpa only [drop_insertZero] using congrArg (dropCoordinate i) h
  have dim := Submodule.finrank_sup_add_finrank_inf_eq B (ℝ ∙ u)
  rw [eq,dis.eq_bot,finrank_bot,add_zero,finrank_span_singleton un] at dim
  change Module.finrank ℝ A + 1 = Module.finrank ℝ T
  rw [(Submodule.equivMapOfInjective _ inj A).finrank_eq]
  exact dim.symm

private theorem chartVector_ne_zero {n : ℕ} (i : Fin (n+1)) (x : Space n) : chartVector i x ≠ 0 := by
  intro e
  have h := congrArg (fun v : Space (n+1) => v i) e
  simpa [chartVector,insertZero] using h

def gnomonic {n : ℕ} (i : Fin (n+1)) (x : Space n) : Sphere (n+1) :=
  ⟨‖chartVector i x‖⁻¹ • chartVector i x,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (chartVector_ne_zero i x))])⟩

def chartInverse {n : ℕ} (i : Fin (n+1)) (u : Sphere (n+1)) : Space n :=
  (-u.val i)⁻¹ • dropCoordinate i u.val

theorem chartVector_drop {n : ℕ} (i : Fin (n+1)) (x : Space n) :
    dropCoordinate i (chartVector i x) = x := by
  ext k
  simp [chartVector,dropCoordinate,insertZero,Fin.succAbove_ne]

theorem gnomonic_coordinate {n : ℕ} (i : Fin (n+1)) (x : Space n) :
    (gnomonic i x).val i = -‖chartVector i x‖⁻¹ := by
  simp [gnomonic,chartVector,insertZero]

theorem chartInverse_gnomonic {n : ℕ} (i : Fin (n+1)) (x : Space n) :
    chartInverse i (gnomonic i x) = x := by
  rw [chartInverse,gnomonic_coordinate,neg_neg,inv_inv]
  change ‖chartVector i x‖ • dropCoordinate i (‖chartVector i x‖⁻¹ • chartVector i x) = x
  rw [map_smul,chartVector_drop,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (chartVector_ne_zero i x)),one_smul]

theorem gnomonic_chartInverse {n : ℕ} (i : Fin (n+1)) (u : Sphere (n+1)) (hu : u.val i < 0) :
    gnomonic i (chartInverse i u) = u := by
  have eq : (-u.val i) • chartVector i (chartInverse i u) = u.val := chartVector_scaled i hu
  have eqn := congrArg norm eq
  rw [norm_smul,Real.norm_of_nonneg (neg_pos.mpr hu).le,mem_sphere_zero_iff_norm.mp u.property] at eqn
  apply Subtype.ext
  change ‖chartVector i (chartInverse i u)‖⁻¹ • chartVector i (chartInverse i u) = u.val
  rwa [← eq_inv_of_mul_eq_one_left eqn]

theorem continuous_gnomonic {n : ℕ} (i : Fin (n+1)) : Continuous (gnomonic i) := by
  have c : Continuous (chartVector i) :=
    (insertZero i).continuous_of_finiteDimensional.sub continuous_const
  exact ((c.norm.inv₀ fun x => norm_ne_zero_iff.mpr (chartVector_ne_zero i x)).smul c).subtype_mk _

/-- Gnomonic projection onto the open hemisphere with negative coordinate `i`. -/
def gnomonicHomeomorph {n : ℕ} (i : Fin (n+1)) :
    Space n ≃ₜ {u : Sphere (n+1) // u.val i < 0} where
  toFun x := ⟨gnomonic i x,by
    rw [gnomonic_coordinate]
    exact neg_lt_zero.mpr (inv_pos.mpr (norm_pos_iff.mpr (chartVector_ne_zero i x)))⟩
  invFun u := chartInverse i u.val
  left_inv := chartInverse_gnomonic i
  right_inv u := Subtype.ext (gnomonic_chartInverse i u.val u.property)
  continuous_toFun := (continuous_gnomonic i).subtype_mk _
  continuous_invFun := by
    have hc : Continuous (fun u : {u : Sphere (n+1) // u.val i < 0} => u.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    have c : Continuous (fun u : {u : Sphere (n+1) // u.val i < 0} => -u.val.val i) :=
      ((PiLp.continuous_apply 2 _ i).comp hc).neg
    exact (c.inv₀ (fun u => neg_ne_zero.mpr u.property.ne)).smul
      ((dropCoordinate i).continuous_of_finiteDimensional.comp hc)

theorem span_touchingCone_pos_scale {n : ℕ} (K : Body n) (u : Space n) {a : ℝ} (ha : 0 < a) :
    Submodule.span ℝ (touchingCone K (a • u)) = Submodule.span ℝ (touchingCone K u) := by
  have ef : exposedFace K (a • u) = exposedFace K u := by
    ext z
    change (z ∈ K ∧ ⟪a • u,z⟫ = h K (a • u)) ↔ (z ∈ K ∧ ⟪u,z⟫ = h K u)
    simp only [real_inner_smul_left,h_smul_normal K u ha.le,mul_right_inj' ha.ne']
  have en : faceNormalCone K (a • u) = faceNormalCone K u := by unfold faceNormalCone; rw [ef]
  ext w
  rw [mem_span_touchingCone_iff,mem_span_touchingCone_iff,en]
  simp only [smul_smul]
  refine ⟨fun ⟨t,ht,hp,hm⟩ => ⟨t*a,mul_nonneg ht ha.le,hp,hm⟩,?_⟩
  rintro ⟨t,ht,hp,hm⟩
  refine ⟨t/a,div_nonneg ht ha.le,?_,?_⟩ <;> rwa [div_mul_cancel₀ _ ha.ne']

/-- Intrinsic extreme points of a tuple of convex functions, in terms of the
dimension of its affine directions on every nonempty subcollection. -/
def functionExtremePoints {m n : ℕ} (F : Fin m → Space n → ℝ) : Set (Space n) :=
  {x | ∀ I : Finset (Fin m), I.Nonempty →
    Module.finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (∑ j ∈ I, F j) x)) + I.card ≤ n}

/-- Extreme directions in a gnomonic chart, for arbitrary compact convex bodies,
including flat bodies. -/
theorem gnomonic_extreme_iff {m n : ℕ} (i : Fin (n+1)) (C : Fin m → Body (n+1)) (x : Space n) :
    gnomonic i x ∈ extremeDirections C ↔ x ∈ functionExtremePoints (fun j => chartFunction i (C j)) := by
  classical
  have sumChart (I : Finset (Fin m)) :
      chartFunction i (∑ j ∈ I, C j) = ∑ j ∈ I, chartFunction i (C j) := by
    induction I using Finset.induction_on with
    | empty => ext y; simp [chartFunction]
    | insert a I ha ih =>
      simp only [Finset.sum_insert ha]
      funext y
      change h _ _ = chartFunction i (C a) y + (∑ j ∈ I, chartFunction i (C j)) y
      simp only [h_add,← ih,chartFunction]
  have each (I : Finset (Fin m)) :
      I.card ≤ Module.finrank ℝ (Submodule.span ℝ (touchingCone (∑ j ∈ I, C j) (gnomonic i x).val))ᗮ ↔
      Module.finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (∑ j ∈ I, chartFunction i (C j)) x)) +
        I.card ≤ n := by
    let K := ∑ j ∈ I, C j
    have hdim := chart_flat_finrank i K x
    have horth := (Submodule.span ℝ (touchingCone K (chartVector i x))).finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace,Fintype.card_fin] at horth
    change I.card ≤ Module.finrank ℝ (Submodule.span ℝ (touchingCone K
      (‖chartVector i x‖⁻¹ • chartVector i x)))ᗮ ↔ _
    rw [span_touchingCone_pos_scale K _ (inv_pos.mpr (norm_pos_iff.mpr (chartVector_ne_zero i x))),← sumChart]
    change _ ↔ Module.finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (chartFunction i K) x)) + I.card ≤ n
    omega
  exact ⟨fun hu I hI => (each I).mp (hu I hI),fun hx I hI => (each I).mpr (hx I hI)⟩

end Extrusion
end AFEquality
