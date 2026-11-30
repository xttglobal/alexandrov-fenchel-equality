/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallLeafSection

/-! The tensor carried by one kink leaf, tested on all planar Borel sets.
The planar cofactor measure in mixed Alexandrov coordinates is twice the
rank-one quadratic test tensor of the planar entry. -/

noncomputable section
namespace AFEquality.Extrusion.WallLeaf
open Set MeasureTheory Function Filter
open scoped Topology RealInnerProductSpace NNReal ENNReal

variable (W : MixedChartWindow 3) (V : MixedChartWindow 2)

/-- In the window interior the representative has exactly the original slopes. -/
theorem representative_fiber {m : ℕ} (A : MixedChartWindow (m+1)) (i : Fin (m+2)) (f : A.Entry)
    {x : Space (m+1)} (hx : x ∈ interior A.region) :
    chartSlopeFiber i (A.representative i f) x = {p | innerSL ℝ p ∈ subgradOn A.domain f.val x} := by
  ext p
  unfold chartSlopeFiber
  rw [mem_setOf_eq,← subgrad_chartFunction_iff]
  rw [subgradOn_eq_of_eventuallyEq isOpen_univ A.isOpen (convexOn_chartFunction i _)
    f.property (mem_univ x) (A.subset (interior_subset hx))
    (Filter.mem_of_superset (isOpen_interior.mem_nhds hx) (fun y hy => A.representative_eq i f (interior_subset hy)))]

private theorem window_eval {m : ℕ} (A : MixedChartWindow (m+1)) (i : Fin (m+2))
    (F : Fin (m+1) → A.Entry) (C : Fin (m+1) → Body (m+2))
    (rep : ∀ j, EqOn (chartFunction i (C j)) (F j).val A.region)
    {D : Set (Space (m+1))} (ms : MeasurableSet D) (inc : D ⊆ interior A.region) :
    A.mass i F D = bodyChartMeasure i C D := by
  rw [A.mass_eq_restrict_of_representation i F C rep,Measure.restrict_apply ms,inter_eq_left.mpr inc]

/-- The mixed mass factor of one kink for arbitrary convex partners. Only
the slopes of the kinked entry on the measured set enter the hypothesis. -/
theorem one_leaf_mass (g : W.Entry) (F : Fin 2 → W.Entry) (f : Fin 2 → V.Entry)
    (q : Space 3) (k : ℝ≥0) (window : plane '' V.region ⊆ W.region)
    (slice : ∀ j, EqOn ((F j).val ∘ plane) (f j).val V.region)
    {E : Set (Space 2)} (me : MeasurableSet E) (inc : E ⊆ interior V.region)
    (inside : plane '' E ⊆ interior W.region)
    (kink : ∀ x ∈ E, {p | innerSL ℝ p ∈ subgradOn W.domain g.val (plane x)} =
      (fun t : ℝ => q + t • normal) '' Icc 0 (k:ℝ)) :
    W.mass 0 (Fin.cons g F) (plane '' E) = (k / 3 : ℝ≥0) • V.mass 0 f E := by
  let B := W.representative 0 ∘ F
  have rep (j) : EqOn (chartFunction 0 (project 1 (B j))) (f j).val V.region := by
    intro y hy
    rw [planar_chart]
    exact (W.representative_eq 0 (F j) (window (mem_image_of_mem _ hy))).trans (slice j hy)
  rw [window_eval V 0 f (project 1 ∘ B) rep me inc,← hinge_chart q k B me]
  rw [window_eval W 0 (Fin.cons g F) (Fin.cons (W.representative 0 g) B)
    (fun j => Fin.cases (W.representative_eq 0 g) (fun a => W.representative_eq 0 (F a)) j)
    (plane_embedding.measurableEmbedding.measurableSet_image.mpr me) inside]
  apply bodyChartMeasure_eq_of_slopeFibers
  rintro j _ ⟨x,hx,rfl⟩
  refine Fin.cases ?_ (fun _ => rfl) j
  simp only [Fin.cons_zero]
  rw [representative_fiber W 0 g (inside (mem_image_of_mem _ hx)),hinge_fiber,kink x hx]

theorem mass_swap {m : ℕ} (A : MixedChartWindow (m+2)) (i : Fin (m+3))
    (f g : A.Entry) (F : Fin m → A.Entry) :
    A.mass i (Fin.cons f (Fin.cons g F)) = A.mass i (Fin.cons g (Fin.cons f F)) := by
  let H := A.representative i ∘ Fin.cons f (Fin.cons g F)
  have order : A.representative i ∘ Fin.cons g (Fin.cons f F) = H ∘ Equiv.swap 0 1 := by
    funext j
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun b => ?_) a) j
    · simp [H]
    · simp [H]
    · have ne0 : b.succ.succ ≠ 0 := Fin.succ_ne_zero _
      have ne1 : b.succ.succ ≠ 1 := fun h => Fin.succ_ne_zero b (Fin.succ_injective _ h)
      simp [H,Equiv.swap_apply_of_ne_of_ne ne0 ne1]
  unfold MixedChartWindow.mass
  rw [order,bodyChartMeasure_perm]

/-- The tensor-valued one-leaf formula in orthonormal coordinates adapted
to the leaf. Polarization gives all entries, including normal and mixed
components and singular mass on Borel subsets of the patch. -/
theorem one_leaf_tensor (g u : W.Entry) (U : V.Entry) (q : Space 3) (k : ℝ≥0)
    (window : plane '' V.region ⊆ W.region) (slice : EqOn (u.val ∘ plane) U.val V.region)
    {E : Set (Space 2)} (me : MeasurableSet E) (inc : E ⊆ interior V.region)
    (inside : plane '' E ⊆ interior W.region)
    (kink : ∀ x ∈ E, {p | innerSL ℝ p ∈ subgradOn W.domain g.val (plane x)} =
      (fun t : ℝ => q + t • normal) '' Icc 0 (k:ℝ)) (v w : Space 3) :
    W.mixedHessianTensor 0 (Fin.cons g (fun _ => u)) v w (plane '' E) =
      ((k:ℝ)/3) * V.mixedHessianTensor 0 (fun _ => U) (projection v) (projection w) E := by
  let T := W.mixedHessianTensor 0 (Fin.cons g (fun _ => u))
  let S := V.mixedHessianTensor 0 (fun _ => U)
  have diag (a : Space 3) : T a a (plane '' E) = ((k:ℝ)/3) * S (projection a) (projection a) E := by
    have test : EqOn ((W.rankOneQuadratic a).val ∘ plane) (V.rankOneQuadratic (projection a)).val V.region := by
      intro x _
      change ⟪plane x,a⟫^2/2 = ⟪x,projection a⟫^2/2
      rw [inner_insertZero]
    have mass := one_leaf_mass W V g (Fin.cons (W.rankOneQuadratic a) (fun _ => u))
      (Fin.cons (V.rankOneQuadratic (projection a)) (fun _ => U)) q k window
      (fun j => Fin.cases test (fun _ => slice) j) me inc inside kink
    dsimp only [T,S]
    simp only [MixedChartWindow.mixedHessianTensor_diagonal,Measure.toSignedMeasure_apply_measurable me,
      Measure.toSignedMeasure_apply_measurable (plane_embedding.measurableEmbedding.measurableSet_image.mpr me)]
    rw [mass_swap,Measure.real,Measure.real,mass]
    simp [ENNReal.smul_def,smul_eq_mul]
  have both := diag (v+w)
  simp only [map_add,LinearMap.add_apply,_root_.add_apply] at both
  have symT := W.mixedHessianTensor_symm 0 (Fin.cons g (fun _ => u)) w v
  have symS := V.mixedHessianTensor_symm 0 (fun _ => U) (projection w) (projection v)
  change T w v = T v w at symT
  change S (projection w) (projection v) = S (projection v) (projection w) at symS
  rw [symT,symS] at both
  change T v w _ = _ * S _ _ _
  linarith only [both,diag v,diag w]


/-- The plane section of the original chart, with its induced compact window. -/
def sectionWindow (hit : (plane ⁻¹' W.region).Nonempty) : MixedChartWindow 2 where
  domain := plane ⁻¹' W.domain
  isOpen := W.isOpen.preimage plane_embedding.continuous
  convex := W.convex.linear_preimage plane
  region := plane ⁻¹' W.region
  compact := plane_embedding.isCompact_preimage W.compact
  nonempty := hit
  subset := preimage_mono W.subset

def sectionEntry (hit : (plane ⁻¹' W.region).Nonempty) (u : W.Entry) : (sectionWindow W hit).Entry :=
  ⟨u.val ∘ plane,u.property.comp_linearMap plane⟩

/-- Equality of restricted signed measures. The planar entry and window are
the restrictions of the given convex function and the given chart. -/
theorem one_leaf_restrict (g u : W.Entry) (q : Space 3) (k : ℝ≥0)
    (hit : (plane ⁻¹' W.region).Nonempty) {P : Set (Space 2)} (ms : MeasurableSet P)
    (inside : plane '' P ⊆ interior W.region)
    (kink : ∀ x ∈ P, {p | innerSL ℝ p ∈ subgradOn W.domain g.val (plane x)} =
      (fun t : ℝ => q + t • normal) '' Icc 0 (k:ℝ)) (v w : Space 3) :
    (W.mixedHessianTensor 0 (Fin.cons g (fun _ => u)) v w).restrict (plane '' P) =
      ((k:ℝ)/3) • (((sectionWindow W hit).mixedHessianTensor 0 (fun _ => sectionEntry W hit u)
        (projection v) (projection w)).restrict P).map plane := by
  let V := sectionWindow W hit
  have inc : P ⊆ interior V.region := (image_subset_iff.mp inside).trans
    (interior_maximal (preimage_mono interior_subset) (isOpen_interior.preimage plane_embedding.continuous))
  ext A ma
  let E := plane ⁻¹' A ∩ P
  have me : MeasurableSet E := (ma.preimage plane_embedding.continuous.measurable).inter ms
  have im : A ∩ plane '' P = plane '' E := by
    ext x
    constructor
    · rintro ⟨hx,⟨y,hy,rfl⟩⟩
      exact ⟨y,⟨hx,hy⟩,rfl⟩
    · rintro ⟨y,⟨hy,hp⟩,rfl⟩
      exact ⟨hy,⟨y,hp,rfl⟩⟩
  rw [VectorMeasure.restrict_apply _ (plane_embedding.measurableEmbedding.measurableSet_image.mpr ms) ma,
    im,_root_.smul_apply,smul_eq_mul,VectorMeasure.map_apply _ plane_embedding.continuous.measurable ma,
    VectorMeasure.restrict_apply _ ms (ma.preimage plane_embedding.continuous.measurable)]
  exact one_leaf_tensor W V g u (sectionEntry W hit u) q k (image_preimage_subset _ _) (fun _ _ => rfl)
    me (inter_subset_right.trans inc) ((image_mono inter_subset_right).trans inside) (fun x hx => kink x hx.2) v w

end AFEquality.Extrusion.WallLeaf
