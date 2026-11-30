/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.UniformLift

/-! Uniform convergence and bounded constituents through one block replacement
in the rough-block reduction. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set Filter Metric
open scoped Topology
variable {n d q m : ℕ}

/-- Both support functions in each difference may be chosen from one fixed ambient body. -/
def BoundedDifferenceSequence (F : ℕ → differenceSpace n) : Prop :=
  ∃ (H : Body n) (K L : ℕ → Body n), ∀ j, K j ≤ H ∧ L j ≤ H ∧ F j = asDifference (K j) (L j)

theorem boundedDifferenceSequence_const (f : differenceSpace n) : BoundedDifferenceSequence (fun _ => f) := by
  obtain ⟨P,Q,e⟩ := f.property
  refine ⟨hullPair P Q,fun _ => P,fun _ => Q,fun _ => ⟨?_,?_,Subtype.ext e⟩⟩
  · exact subset_union_left.trans ((subset_convexHull ℝ _).trans subset_closure)
  · exact subset_union_right.trans ((subset_convexHull ℝ _).trans subset_closure)

/-- The next residual, using the canonical spherical-L² representative. -/
def blockResidual (S : Submodule ℝ (Space (q+(m+1)+1))) (s : Module.finrank ℝ S = m+2)
    (c : Module.finrank ℝ Sᗮ = q) (B : Fin q → Body (q+(m+1)+1)) {γ : ℝ} (hg : 0 < γ) :
    differenceSpace (q+(m+1)+1) →ₗ[ℝ] differenceSpace (q+(m+1)+1) :=
  LinearMap.id - (intrinsicLift S s).comp ((centeredDifference m).comp (blockProjection S s c B hg))

@[simp] theorem blockResidual_of_zero_projection (S : Submodule ℝ (Space (q+(m+1)+1)))
    (s : Module.finrank ℝ S = m+2) (c : Module.finrank ℝ Sᗮ = q) (B : Fin q → Body (q+(m+1)+1))
    {γ : ℝ} (hg : 0 < γ) (f : differenceSpace (q+(m+1)+1)) (hz : blockProjection S s c B hg f = 0) :
    blockResidual S s c B hg f = f := by simp [blockResidual,hz]

/-- Subtracting a projected component removes this block exactly. -/
@[simp] theorem blockProjection_residual (S : Submodule ℝ (Space (q+(m+1)+1)))
    (s : Module.finrank ℝ S = m+2) (c : Module.finrank ℝ Sᗮ = q) (B : Fin q → Body (q+(m+1)+1))
    (hg : 0 < blockNormalization S c B) (f : differenceSpace (q+(m+1)+1)) :
    blockProjection S s c B hg (blockResidual S s c B hg f) = 0 := by
  change blockProjection S s c B hg (f-intrinsicLift S s (centeredDifference m (blockProjection S s c B hg f))) = 0
  rw [map_sub,projection_lift_self,centeredDifference_class,sub_self]

private theorem bounded_subtract_lift (S : Submodule ℝ (Space n)) (s : Module.finrank ℝ S = d)
    (F : ℕ → differenceSpace n) (p : ℕ → differenceSpace d) (hF : BoundedDifferenceSequence F)
    (T : ℝ) (X Y : ℕ → Body d) (h : ∀ j, (X j : Set (Space d)) ⊆ closedBall 0 T ∧
      (Y j : Set (Space d)) ⊆ closedBall 0 T ∧ (p j).val = (asDifference (X j) (Y j)).val) :
    BoundedDifferenceSequence (fun j => F j - intrinsicLift S s (p j)) := by
  obtain ⟨H,K,L,all⟩ := hF
  let D : Body d := ⟨closedBall 0 (max T 0),convex_closedBall _ _,isCompact_closedBall _ _,
    ⟨0,mem_closedBall_self (le_max_right _ _)⟩⟩
  have bound {M : Body n} (hm : M ≤ H) {Z : Body d} (hz : (Z : Set (Space d)) ⊆ closedBall 0 T) :
      M + includeBody S s Z ≤ H + includeBody S s D := by
    rintro _ ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨x,hm hx,_,⟨y,closedBall_subset_closedBall (le_max_left _ _) (hz hy),rfl⟩,rfl⟩
  refine ⟨H + includeBody S s D,fun j => K j + includeBody S s (Y j),fun j => L j + includeBody S s (X j),fun j =>
    ⟨bound (all j).1 (h j).2.1,bound (all j).2.1 (h j).1,?_⟩⟩
  have rep : p j = asDifference (X j) (Y j) := Subtype.ext (h j).2.2
  change F j - intrinsicLift S s (p j) = asDifference (K j + includeBody S s (Y j)) (L j + includeBody S s (X j))
  rw [(all j).2.2,rep,intrinsicLift_difference]
  apply Subtype.ext
  change (sphereSupport (K j)-sphereSupport (L j)) - (sphereSupport _ - sphereSupport _) = sphereSupport _-sphereSupport _
  rw [supportMap_add,supportMap_add]; abel

/-- One update in the finite replacement induction preserves uniform convergence and
permits the next support-difference inputs to be chosen in a common body. -/
theorem uniform_block_residual_update (S : Submodule ℝ (Space (q+(m+1)+1)))
    (s : Module.finrank ℝ S = m+2) (c : Module.finrank ℝ Sᗮ = q)
    {Bs : ℕ → Fin q → Body (q+(m+1)+1)} {B : Fin q → Body (q+(m+1)+1)} (hb : Tendsto Bs atTop (𝓝 B))
    (gs : ∀ j, 0 < blockNormalization S c (Bs j)) (hg : 0 < blockNormalization S c B)
    {F : ℕ → differenceSpace (q+(m+1)+1)} {f : differenceSpace (q+(m+1)+1)}
    (bF : BoundedDifferenceSequence F) (hf : Tendsto (fun j => (F j).val) atTop (𝓝 f.val)) :
    let R := fun j => blockResidual S s c (Bs j) (gs j) (F j)
    Tendsto (fun j => (R j).val) atTop (𝓝 (blockResidual S s c B hg f).val) ∧ BoundedDifferenceSequence R := by
  obtain ⟨H,K,L,all⟩ := bF
  have rep (j : ℕ) : asDifference (K j) (L j) = F j := (all j).2.2.symm
  obtain ⟨cv,T,X,Y,bd⟩ := continuous_centered_block_projection S s c hb gs hg K L H
    (fun j => (all j).1) (fun j => (all j).2.1) f (hf.congr fun j => congrArg Subtype.val (rep j).symm)
  simp only [rep] at cv bd
  let P := fun j => centeredDifference m (blockProjection S s c (Bs j) (gs j) (F j))
  let p := centeredDifference m (blockProjection S s c B hg f)
  have cp : Tendsto P atTop (𝓝 p) := tendsto_subtype_rng.mpr cv
  have lift : Tendsto (fun j => (intrinsicLift S s (P j)).val) atTop (𝓝 (intrinsicLift S s p).val) :=
    tendsto_subtype_rng.mp (((intrinsicLift_continuous S s).tendsto p).comp cp)
  exact ⟨hf.sub lift,bounded_subtract_lift S s F P ⟨H,K,L,all⟩ T X Y bd⟩

end AFEquality.SubspaceProduct
