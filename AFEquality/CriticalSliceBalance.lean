/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.DistinguishedSlotBalance
import AFEquality.SurvivingBlockLifts
import AFEquality.EquatorialSupports

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory FacetMatrix.SimpleFacetChart
open scoped RealInnerProductSpace
variable {k n r : ℕ}

theorem h_tangentEquator (u : Sphere (n+1)) (K : Body (n+1)) (z : Sphere n) :
    h K (tangentEquator u z).val=h (linearImage (tangentCoordinates u) K) z.val :=
  support_tangentEquator u K z

private theorem image_composite (L : Space n →ₗ[ℝ] Space r) (S : Submodule ℝ (Space n)) {d : ℕ}
    (sd : Module.finrank ℝ S=d) (M : Body d) :
    linearImage (L.comp (includeCoordinates S sd).toLinearMap) M=linearImage L (includeBody S sd M) := by
  apply SetLike.coe_injective
  change _ = L '' ((includeCoordinates S sd) '' (M : Set _))
  rw [image_image]
  rfl

set_option maxHeartbeats 900000 in
/-- The proportional projected head can be absorbed into a
balanced distinguished summand and a single translation. -/
theorem balance_head_on_slice (H : Body (k+3)) (D : Fin k → Body (k+3)) (hc : CriticalCollection (Fin.cons H D))
    (G : BlockIndex (Fin.cons H D)) (head : 0 ∈ G.val)
    (u : Sphere (k+3)) (hu : u.val ∈ (affineSpan ℝ (H : Set (Space (k+3)))).direction)
    (M N : Body (G.val.card+1)) (a : ℝ) :
    ∃ (t : Space (k+3)) (b : BalancedBlock G), ∀ z : Sphere (k+2),
      let x := (tangentEquator u z).val
      h (G.embed M) x-h (G.embed N) x+a*h H x=⟪x,t⟫+b.eval x := by
  let C : Fin (k+1) → Body (k+3) := Fin.cons H D
  let S := collectionSpan C G.val
  let d := G.property.2.1
  let p := orthogonalCoordinates S d
  let L := tangentCoordinates u
  let F := L.comp (includeCoordinates S d).toLinearMap
  let K := orthogonalBody S d H
  have slot (i : Fin (k+1)) (hi : i ∈ G.val) : (affineSpan ℝ (C i : Set (Space (k+3)))).direction ≤ S :=
    Finset.le_sup (f:=fun j => (affineSpan ℝ (C j : Set (Space (k+3)))).direction) hi
  have inside := slot 0 head
  obtain ⟨v,aff⟩ := translated_include_projection S d H inside
  let lo := max (-a) 0
  let hi := max a 0
  have lo0 : 0 ≤ lo := le_max_right .. 
  have hi0 : 0 ≤ hi := le_max_right .. 
  have scalar : hi-lo=a := by
    rcases le_total a 0 with le|le
    · simp [hi,lo,max_eq_right le,max_eq_left (neg_nonneg.mpr le)]
    · simp [hi,lo,max_eq_left le,max_eq_right (neg_nonpos.mpr le)]
  have ui := include_project_of_mem S d (inside hu)
  have nz : p u.val ≠ 0 := by
    intro zero
    change includeCoordinates S d (p u.val)=u.val at ui
    rw [zero,map_zero] at ui
    have h := mem_sphere_zero_iff_norm.mp u.property
    simpa [← ui] using h
  have kill : F (p u.val)=0 := by
    change L (includeCoordinates S d (p u.val))=0
    rw [ui]
    exact LinearMap.mem_ker.mp ((tangentCoordinates_ker u).symm ▸ Submodule.mem_span_singleton_self u.val)
  obtain ⟨P,Q,pp,qq,bal⟩ := adjust_critical_segment G.references
    (intrinsic_block_critical C G.val hc d) (M+hi • K) (N+lo • K) F (p u.val) nz kill
  let b : BalancedBlock G := ⟨P,Q,bal⟩
  refine ⟨a • v,b,fun z => ?_⟩
  let x := (tangentEquator u z).val
  have transfer (B E : Body (G.val.card+1)) (eq : linearImage F B=linearImage F E) :
      h (G.embed B) x=h (G.embed E) x := by
    rw [h_tangentEquator,h_tangentEquator]
    exact congrArg (h · z.val) ((image_composite L S d B).symm.trans (eq.trans (image_composite L S d E)))
  have headh : h H x=h K (p x)+⟪x,v⟫ := by
    conv_lhs => rw [aff,h_add,h_includeBody,h_point]
  change h (G.embed M) x-h (G.embed N) x+a*h H x=⟪x,a • v⟫+(h (G.embed P) x-h (G.embed Q) x)
  rw [transfer P _ pp,transfer Q _ qq,headh,real_inner_smul_right]
  simp only [BlockIndex.embed,h_includeBody,h_add,h_smul hi0,h_smul lo0]
  change h M (p x)-h N (p x)+a*(h K (p x)+⟪x,v⟫)=_
  linear_combination -(h K (p x))*scalar

end AFEquality.SubspaceProduct
