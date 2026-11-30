/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BlockMeasureRelations
import AFEquality.FacetWeightsAll
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms

/-! An ambient mixed-volume functional on finite signed atomic measures in a subspace. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped RealInnerProductSpace

private theorem functional_of_relations {I W : Type*} [AddCommGroup W] [Module ℝ W]
    (a : I → W) (b : I → ℝ)
    (rel : ∀ (m : ℕ) (i : Fin m → I) (c : Fin m → ℝ),
      ∑ j, c j • a (i j) = 0 → ∑ j, c j * b (i j) = 0) :
    ∃ L : W →ₗ[ℝ] ℝ, ∀ i, L (a i) = b i := by
  classical
  let A := Finsupp.linearCombination ℝ a
  let B := Finsupp.linearCombination ℝ b
  have ker : LinearMap.ker A ≤ LinearMap.ker B := by
    intro z hz
    let e := (Fintype.equivFin z.support).symm
    change z.sum (fun i c => c • a i) = 0 at hz
    change z.sum (fun i c => c • b i) = 0
    have out := rel _ (fun j => (e j : I)) (fun j => z (e j)) (by
      rw [e.sum_comp (fun x : z.support => z x • a x),z.support.sum_coe_sort (fun x => z x • a x)]
      exact hz)
    rw [e.sum_comp (fun x : z.support => z x * b x),z.support.sum_coe_sort (fun x => z x * b x)] at out
    exact out
  let F := ((LinearMap.ker A).liftQ B ker).comp A.quotKerEquivRange.symm.toLinearMap
  obtain ⟨L,hL⟩ := F.exists_extend
  refine ⟨L, fun i => ?_⟩
  let z : I →₀ ℝ := Finsupp.single i 1
  have az : A z = a i := by simp [A,z]
  have bz : B z = b i := by simp [B,z]
  have ev := LinearMap.congr_fun hL (A.rangeRestrict z)
  change L (A z) = (LinearMap.ker A).liftQ B ker (A.quotKerEquivRange.symm ⟨A z,_⟩) at ev
  rw [LinearMap.quotKerEquivRange_symm_apply_image] at ev
  change L (A z) = B z at ev
  rwa [az,bz] at ev

variable {n q m : ℕ}

/-- Discrete mixed area of a polytopal tuple, with each face weight as its coefficient. -/
def faceAtoms (A : Fin (m+1) → Body (m+2)) (hA : ∀ i, IsPolytope (A i)) :
    Sphere (m+2) →₀ ℝ := by
  classical
  let S := (polytopal_face_weights_all_tests A hA).choose
  exact ∑ u ∈ S, Finsupp.single u (mixedVolume (fun i => projectedFace (A i) u))

theorem faceAtoms_apply (A : Fin (m+1) → Body (m+2)) (hA : ∀ i, IsPolytope (A i))
    (u : Sphere (m+2)) : faceAtoms A hA u = mixedVolume (fun i => projectedFace (A i) u) := by
  classical
  let S := (polytopal_face_weights_all_tests A hA).choose
  let W := fun v => mixedVolume (fun i => projectedFace (A i) v)
  have hS : ∀ v, W v ≠ 0 → v ∈ S := (polytopal_face_weights_all_tests A hA).choose_spec.2.1
  change (∑ v ∈ S, Finsupp.single v (W v)) u = W u
  rw [Finsupp.finsetSum_apply]
  by_cases hu : u ∈ S
  · simp [Finsupp.single_apply,hu]
  · have zero : W u = 0 := by_contra fun h => hu (hS u h)
    simp [Finsupp.single_apply,hu,zero]

theorem faceAtoms_test (A : Fin (m+1) → Body (m+2)) (hA : ∀ i, IsPolytope (A i))
    (P : Body (m+2)) :
    Finsupp.linearCombination ℝ (fun u : Sphere (m+2) => h P u.val) (faceAtoms A hA) =
      ((m+2 : ℕ) : ℝ) * mixedVolume (Fin.cons P A) := by
  classical
  obtain eq := (polytopal_face_weights_all_tests A hA).choose_spec.2.2 P
  simpa [faceAtoms,map_sum,Finsupp.linearCombination_single,smul_eq_mul,mul_comm] using eq

/-- A linear functional on all finite signed atomic measures takes the prescribed ambient
mixed-volume values on the intrinsic polytopal mixed area measures. -/
theorem exists_composite_functional
    (S : Submodule ℝ (Space (q+(m+1)+1))) (s : Module.finrank ℝ S = m+2)
    (c : Module.finrank ℝ Sᗮ = q) (B : Fin q → Body (q+(m+1)+1)) (X : Body (q+(m+1)+1)) :
    ∃ L : (Sphere (m+2) →₀ ℝ) →ₗ[ℝ] ℝ,
      ∀ (A : Fin (m+1) → Body (m+2)) (hA : ∀ i, IsPolytope (A i)),
        L (faceAtoms A hA) = mixedVolume (Fin.cons X (Fin.append B (includeBody S s ∘ A))) := by
  let I := { A : Fin (m+1) → Body (m+2) // ∀ i, IsPolytope (A i) }
  let a : I → _ := fun i => faceAtoms i.val i.property
  let b : I → ℝ := fun i => mixedVolume (Fin.cons X (Fin.append B (includeBody S s ∘ i.val)))
  obtain ⟨L,hl⟩ : ∃ L : (Sphere (m+2) →₀ ℝ) →ₗ[ℝ] ℝ, ∀ i, L (a i) = b i := by
    apply functional_of_relations
    intro t i w hw
    apply orthogonal_block_relation S s c (fun j => (i j).val) w _ B X
    intro P
    let H := Finsupp.linearCombination ℝ (fun u : Sphere (m+2) => h P u.val)
    have h₀ := congrArg H hw
    have e (j : Fin t) : H (a (i j)) = ((m+2 : ℕ) : ℝ) * mixedVolume (Fin.cons P (i j).val) :=
      faceAtoms_test _ _ _
    simp only [map_sum,map_smul,map_zero,smul_eq_mul,e] at h₀
    simp_rw [mul_left_comm (w _)] at h₀
    rw [← Finset.mul_sum,mul_eq_zero] at h₀
    exact h₀.resolve_left (by positivity)
  exact ⟨L,fun A hA => hl ⟨A,hA⟩⟩

end AFEquality.SubspaceProduct
