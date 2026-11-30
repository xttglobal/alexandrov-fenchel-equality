/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SimpleSupportFan
import AFEquality.Auxiliary

/-! Determining a body on a coarser fan from the tight support heights of a simple presentation. -/

noncomputable section
namespace AFEquality.FacetMatrix
open Set
open scoped RealInnerProductSpace
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_active_exposes_vertex (K : Body n) (u : ι → Space n) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion u b) {x : Space n} (hx : x ∈ K)
    (separate : Function.Injective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫)) :
    exposedFace K (∑ i ∈ activeSet u b x, u i) = {x} := by
  classical
  let A := activeSet u b x
  let w := ∑ i ∈ A, u i
  have eqb (i : ι) (hi : i ∈ A) : ⟪u i,x⟫ = b i := (Finset.mem_filter.mp hi).2
  have eqv : ⟪w,x⟫ = ∑ i ∈ A, b i := by
    rw [sum_inner]
    exact Finset.sum_congr rfl eqb
  have bound (y : Space n) (hy : y ∈ K) : ⟪w,y⟫ ≤ ⟪w,x⟫ := by
    rw [eqv, sum_inner]
    exact Finset.sum_le_sum fun i _ => (he ▸ hy : y ∈ supportRegion u b) i
  have hw : ⟪w,x⟫ = h K w := le_antisymm (le_support K (innerSL ℝ w) hx) ((support_le K _).2 bound)
  ext y
  constructor
  · intro hy
    have heq : ⟪w,y⟫ = ⟪w,x⟫ := hy.2.trans hw.symm
    have hsum : ∑ i ∈ A, (b i-⟪u i,y⟫) = 0 := by
      rw [Finset.sum_sub_distrib, ← sum_inner, heq, eqv, sub_self]
    have nonneg (i) (_ : i ∈ A) : 0 ≤ b i-⟪u i,y⟫ :=
      sub_nonneg.mpr ((he ▸ hy.1 : y ∈ supportRegion u b) i)
    apply separate
    funext i
    exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg nonneg).mp hsum i i.property)).symm.trans
      (eqb i i.property).symm
  · rintro rfl
    exact ⟨hx,hw⟩

private theorem exposed_singleton_add_ray (K : Body n) {w v x : Space n}
    (hw : exposedFace K w = {x}) (hv : x ∈ exposedFace K v) {t : ℝ} (ht : 0 ≤ t) :
    exposedFace K (w+t • v) = {x} := by
  have hx : x ∈ exposedFace K w := hw ▸ mem_singleton _
  have bound (y : Space n) (hy : y ∈ K) : ⟪w+t • v,y⟫ ≤ ⟪w+t • v,x⟫ := by
    simp only [inner_add_left,real_inner_smul_left,hx.2,hv.2]
    exact add_le_add (le_support K (innerSL ℝ w) hy)
      (mul_le_mul_of_nonneg_left (le_support K (innerSL ℝ v) hy) ht)
  have ha : ⟪w+t • v,x⟫ = h K (w+t • v) :=
    le_antisymm (le_support K (innerSL ℝ (w+t • v)) hx.1) ((support_le K _).2 bound)
  ext y
  constructor
  · intro hy
    have h := hy.2.trans ha.symm
    simp only [inner_add_left,real_inner_smul_left] at h
    rw [← hw]
    refine ⟨hy.1, le_antisymm (le_support K (innerSL ℝ w) hy.1) ?_⟩
    have H := mul_le_mul_of_nonneg_left (le_support K (innerSL ℝ v) hy.1) ht
    change t * ⟪v,y⟫ ≤ t * AFEquality.h K v at H
    rw [← hv.2] at H
    rw [← hx.2]
    linarith
  · rintro rfl
    exact ⟨hx.1,ha⟩

/-- One vertex of the coarse body supports all directions supported at the chosen
vertex of the simple refining presentation. The selected point may be any point
of the coarse face exposed by the sum of its active fine normals. -/
theorem coarse_face_contains_vertex_normal_cone (K P : Body n) {w x : Space n}
    (href : faceRefines K P) (hvert : exposedFace K w = {x})
    {y : Space n} (hy : y ∈ exposedFace P w) {v : Space n} (hx : x ∈ exposedFace K v) :
    y ∈ exposedFace P v := by
  refine ⟨hy.1, le_antisymm (le_support P (innerSL ℝ v) hy.1) ?_⟩
  obtain ⟨z,hz⟩ := exposedFace_nonempty P v
  by_contra! he
  change ⟪v,y⟫ < h P v at he
  let d := h P v - ⟪v,y⟫
  have hd : 0 < d := sub_pos.mpr he
  let a := ⟪w,y⟫ - ⟪w,z⟫
  have ha : 0 ≤ a := sub_nonneg.mpr (hy.2 ▸ le_support P (innerSL ℝ w) hz.1)
  let t := (a+1)/d
  have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
  have equal := href w (w+t • v) (hvert.trans (exposed_singleton_add_ray K hvert hx ht).symm)
  have hyy : y ∈ exposedFace P (w+t • v) := equal ▸ hy
  have H := le_support P (innerSL ℝ (w+t • v)) hz.1
  change ⟪w+t • v,z⟫ ≤ h P (w+t • v) at H
  rw [← hyy.2] at H
  simp only [inner_add_left,real_inner_smul_left,hz.2] at H
  have cancel : t*d = a+1 := div_mul_cancel₀ _ hd.ne'
  dsimp only [d,a] at cancel
  linarith only [H, cancel, mul_sub t (h P v) ⟪v,y⟫]

/-- Support values at the finitely many tight facet labels determine any body
whose normal fan is coarser, including lower-dimensional bodies. -/
theorem eq_of_support_on_simple_fan (K P Q : Body n) (u : ι → Space n) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion u b)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Injective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫))
    (hp : faceRefines K P) (hq : faceRefines K Q)
    (hh : ∀ i, h K (u i) = b i → h P (u i) = h Q (u i)) : P = Q := by
  classical
  apply support_injective
  funext f
  let v := (InnerProductSpace.toDual ℝ (Space n)).symm f
  have hv : innerSL ℝ v = f := ContinuousLinearMap.ext fun y =>
    (InnerProductSpace.toDual_symm_apply (x := y) (y := f))
  rw [← hv]
  let F := exposedFace K v
  have hF := isExposed_exposedFace K v
  obtain ⟨x,hx⟩ := (hF.isCompact K.isCompact).extremePoints_nonempty (exposedFace_nonempty K v)
  have xext := hF.isExtreme.extremePoints_subset_extremePoints hx
  let w := ∑ i ∈ activeSet u b x, u i
  have hw := sum_active_exposes_vertex K u b he hx.1.1 (simple x xext)
  obtain ⟨p,hp'⟩ := exposedFace_nonempty P w
  obtain ⟨q,hq'⟩ := exposedFace_nonempty Q w
  have hpoint : p = q := by
    apply simple x xext
    funext i
    have hei : ⟪u i,x⟫ = b i := (Finset.mem_filter.mp i.property).2
    have hi : h K (u i) = b i := le_antisymm
      ((support_le K _).mpr fun y hy => (he ▸ hy : y ∈ supportRegion u b) i)
      (hei ▸ le_support K (innerSL ℝ (u i)) hx.1.1)
    have xi : x ∈ exposedFace K (u i) := ⟨hx.1.1,hei.trans hi.symm⟩
    exact (coarse_face_contains_vertex_normal_cone K P hp hw hp' xi).2.trans
      ((hh i hi).trans (coarse_face_contains_vertex_normal_cone K Q hq hw hq' xi).2.symm)
  have pp := (coarse_face_contains_vertex_normal_cone K P hp hw hp' hx.1).2
  have qq := (coarse_face_contains_vertex_normal_cone K Q hq hw hq' hx.1).2
  exact pp.symm.trans (hpoint ▸ qq)

/-- The original normal list presents every coarser body, at its own support
heights. This also applies to summands of lower dimension. -/
theorem supportRegion_of_coarser_fan (K P : Body n) (u : ι → Space n) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion u b)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Injective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫))
    (hp : faceRefines K P) : (P : Set _) = supportRegion u (fun i => h P (u i)) := by
  classical
  ext z
  constructor
  · exact fun hz i => le_support P (innerSL ℝ (u i)) hz
  · intro hz
    apply (mem_iff_le_support P z).mpr
    intro f
    let v := (InnerProductSpace.toDual ℝ (Space n)).symm f
    have hv : innerSL ℝ v = f := ContinuousLinearMap.ext fun y =>
      (InnerProductSpace.toDual_symm_apply (x := y) (y := f))
    rw [← hv]
    let F := exposedFace K v
    have hF := isExposed_exposedFace K v
    obtain ⟨x,hx⟩ := (hF.isCompact K.isCompact).extremePoints_nonempty (exposedFace_nonempty K v)
    have xext := hF.isExtreme.extremePoints_subset_extremePoints hx
    let w := ∑ i ∈ activeSet u b x, u i
    have hw := sum_active_exposes_vertex K u b he hx.1.1 (simple x xext)
    obtain ⟨p,ph⟩ := exposedFace_nonempty P w
    have px (i) (hi : ⟪u i,x⟫ = b i) : ⟪u i,p⟫ = h P (u i) := by
      have hi' : h K (u i) ≤ b i := (support_le K _).mpr fun y hy => (he ▸ hy : y ∈ supportRegion u b) i
      exact (coarse_face_contains_vertex_normal_cone K P hp hw ph
        ⟨hx.1.1, le_antisymm (le_support K (innerSL ℝ (u i)) hx.1.1) (hi ▸ hi')⟩).2
    have vbound (y : Space n) (hy : y ∈ supportRegion u b) : ⟪v,y⟫ ≤ ⟪v,x⟫ := by
      rw [← he] at hy
      exact hx.1.2 ▸ le_support K (innerSL ℝ v) hy
    have bound := transfer_supporting_normal u (he ▸ hx.1.1 : x ∈ supportRegion u b) px v vbound z hz
    exact bound.trans_eq (coarse_face_contains_vertex_normal_cone K P hp hw ph hx.1).2

end AFEquality.FacetMatrix
