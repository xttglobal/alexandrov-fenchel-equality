/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SubspaceSphere
import AFEquality.SubspaceProduct

/-! Transfer of arbitrary finite linear relations between intrinsic block measures. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped RealInnerProductSpace NNReal
variable {n q d t : ℕ}

private theorem partial_differences (A : Fin d → Body (d+1)) (B : Body (d+1)) :
    volumeDifferences (List.ofFn A) B = ((d+1).factorial : ℝ) * mixedVolume (Fin.cons B A) +
      volumeDifferences (List.ofFn A) 0 := by
  have h := full_differences (Fin.cons B A) 0
  rw [List.ofFn_cons] at h
  change volumeDifferences (List.ofFn A) (0+B) - volumeDifferences (List.ofFn A) 0 = _ at h
  rw [zero_add] at h
  exact sub_eq_iff_eq_add.mp h

private theorem above_dimension (A : Fin (q+1) → Body q) (K : Body q) :
    volumeDifferences (List.ofFn A) K = 0 := by
  rw [← Fin.cons_self_tail A, List.ofFn_cons]
  change volumeDifferences (List.ofFn (Fin.tail A)) (K+A 0) - volumeDifferences (List.ofFn (Fin.tail A)) K = 0
  rw [full_differences,full_differences,sub_self]

private theorem block_differences (e : Space n ≃ₗ[ℝ] Space q × Space (d+1))
    (hv : ∀ T, volume (e '' T) = volume T) (A : Fin t → Fin d → Body (d+1)) (w : Fin t → ℝ)
    (h : ∀ V, ∑ j, w j * mixedVolume (Fin.cons V (A j)) = 0) (B : List (Body n)) (K : Body n) :
    ∑ j, w j * volumeDifferences (B ++ (List.ofFn (A j)).map (liftBody e)) K =
      (∑ j, w j * volumeDifferences (List.ofFn (A j)) 0) * volumeDifferences (B.map (projectBody e)) (projectBody e K) := by
  induction B generalizing K with
  | nil =>
    apply restricted_linear_relation e hv (fun j => List.ofFn (A j)) w
    intro V
    calc ∑ j, w j * volumeDifferences (List.ofFn (A j)) V =
        ∑ j, (((d+1).factorial : ℝ) * (w j * mixedVolume (Fin.cons V (A j))) +
          w j * volumeDifferences (List.ofFn (A j)) 0) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [partial_differences (A j) V]
          ring
       _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,h,mul_zero,zero_add]
  | cons P B ih =>
    change (∑ j, w j * (volumeDifferences (B ++ _) (K+P) - volumeDifferences (B ++ _) K)) = _
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,ih,ih,← mul_sub]
    simp only [projectBody,linearImage_add]
    rfl

/-- An exact linear relation among the intrinsic one-free-slot mixed-volume tests remains exact in
the ambient space, with any fixed list of the remaining bodies and all slot permutations. -/
theorem mixedVolume_block_relation (e : Space n ≃ₗ[ℝ] Space q × Space (d+1))
    (hv : ∀ T, volume (e '' T) = volume T) (A : Fin t → Fin d → Body (d+1)) (w : Fin t → ℝ)
    (h : ∀ V, ∑ j, w j * mixedVolume (Fin.cons V (A j)) = 0)
    (B : Fin (q+1) → Body n) (D : Fin t → Fin n → Body n)
    (hd : ∀ j, (List.ofFn (D j)).Perm (List.ofFn B ++ (List.ofFn (A j)).map (liftBody e))) :
    ∑ j, w j * mixedVolume (D j) = 0 := by
  have val := block_differences e hv A w h (List.ofFn B) 0
  rw [List.map_ofFn,above_dimension,mul_zero] at val
  simp only [mixedVolume, ← mul_div_assoc, ← Finset.sum_div]
  have hs : (∑ j, w j * volumeDifferences (List.ofFn (D j)) 0) = 0 := by
    simpa only [fun j => volumeDifferences_perm (hd j)] using val
  rw [hs,zero_div]

theorem liftBody_splitting (S : Submodule ℝ (Space n)) (s : Module.finrank ℝ S = d)
    (c : Module.finrank ℝ Sᗮ = q) (K : Body d) : liftBody (splitting S s c) K = includeBody S s K := by
  apply SetLike.coe_injective
  apply image_congr
  intro x _
  change (splitting S s c).symm (0,x) = includeCoordinates S s x
  apply (splitting S s c).injective
  rw [LinearEquiv.apply_symm_apply,splitting_apply,project_include,complementCoordinates_eq_zero]
  exact (((stdOrthonormalBasis ℝ S).reindex (finCongr s)).repr.symm x).property

/-- Transfer of intrinsic mixed-volume test relations using orthonormal
inclusion of block bodies and arbitrary ambient complementary
references. -/
theorem orthogonal_block_relation (S : Submodule ℝ (Space (q+d+1)))
    (s : Module.finrank ℝ S = d+1) (c : Module.finrank ℝ Sᗮ = q)
    (A : Fin t → Fin d → Body (d+1)) (w : Fin t → ℝ) (h : ∀ V, ∑ j, w j * mixedVolume (Fin.cons V (A j)) = 0)
    (B : Fin q → Body (q+d+1)) (X : Body (q+d+1)) :
    ∑ j, w j * mixedVolume (Fin.cons X (Fin.append B (includeBody S s ∘ A j))) = 0 := by
  let e := splitting S s c
  apply mixedVolume_block_relation e (splitting_preserves_volume S s c) A w h (Fin.cons X B)
  intro j
  have eq : liftBody e = includeBody S s := funext (liftBody_splitting S s c)
  simp [eq,List.ofFn_fin_append,List.map_ofFn]

private theorem integral_sum_weighted {m : ℕ} (μ : Fin t → FiniteMeasure (Sphere m))
    (a : Fin t → ℝ≥0) (K : Body m) :
    (∫ u, sphereSupport K u ∂(∑ j, a j • (μ j : Measure _))) =
      ∑ j, (a j : ℝ) * (∫ u, sphereSupport K u ∂(μ j)) := by
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_smul_nnreal_measure]
    rfl
  · intro j _
    exact (sphereSupport K).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Every finite linear relation of intrinsic block area measures gives the same ambient measure
relation. Two nonnegative coefficient families encode the positive and negative parts of any real
relation. No convex-body realization of a signed measure is needed. -/
theorem ambient_block_measure_relation (S : Submodule ℝ (Space (q+d+1)))
    (s : Module.finrank ℝ S = d+1) (c : Module.finrank ℝ Sᗮ = q)
    (A : Fin t → Fin d → Body (d+1)) (a b : Fin t → ℝ≥0) (B : Fin q → Body (q+d+1))
    (h : (∑ j, a j • (mixedAreaMeasure (A j) : Measure (Sphere (d+1)))) =
      ∑ j, b j • (mixedAreaMeasure (A j) : Measure (Sphere (d+1)))) :
    (∑ j, a j • (mixedAreaMeasure (Fin.append B (includeBody S s ∘ A j)) : Measure (Sphere (q+d+1)))) =
      ∑ j, b j • (mixedAreaMeasure (Fin.append B (includeBody S s ∘ A j)) : Measure (Sphere (q+d+1))) := by
  let w := fun j => (a j : ℝ) - (b j : ℝ)
  have sum_eq {m : ℕ} (E : Fin t → Fin m → Body (m+1)) (K : Body (m+1)) :
      (∑ j, (a j : ℝ) * (∫ u, sphereSupport K u ∂(mixedAreaMeasure (E j)))) =
        (∑ j, (b j : ℝ) * (∫ u, sphereSupport K u ∂(mixedAreaMeasure (E j)))) ↔
        ∑ j, w j * mixedVolume (Fin.cons K (E j)) = 0 := by
    simp_rw [(mixedAreaMeasure_represents _).2]
    dsimp only [w]
    simp_rw [mul_left_comm (a _ : ℝ), mul_left_comm (b _ : ℝ), sub_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, sub_eq_zero,
      mul_right_inj' (show ((m+1:ℕ):ℝ) ≠ 0 by positivity)]
  apply measure_ext_support
  intro X
  rw [integral_sum_weighted,integral_sum_weighted]
  apply (sum_eq _ X).mpr
  apply orthogonal_block_relation S s c A w _ B X
  intro V
  apply (sum_eq A V).mp
  rw [← integral_sum_weighted, ← integral_sum_weighted, h]

end AFEquality.SubspaceProduct
