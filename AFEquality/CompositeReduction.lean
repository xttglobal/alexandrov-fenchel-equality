/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CompositeFunctional
import AFEquality.HomogeneousAtoms
import AFEquality.SublinearSupport
import AFEquality.SubadditivePairs
import AFEquality.EssentialCriterion
import Mathlib.Topology.Homeomorph.Lemmas

/-! Reduction of composite-body existence to a comparison of two explicit polytopal tuples. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {q m : ℕ}

/-- A comparison realizing the subadditivity defect of two directions by included polytopes. -/
def HasDefectComparisons (m : ℕ) : Prop := ∀ x y : Space (m+2), LinearIndependent ℝ ![x,y] →
  ∃ (t : ℝ) (_ : 0 < t) (A B : Fin (m+1) → Body (m+2))
    (pA : ∀ i, IsPolytope (A i)) (pB : ∀ i, IsPolytope (B i)),
    (∀ i, (B i : Set (Space (m+2))) ⊆ (A i : Set (Space (m+2)))) ∧
    faceAtoms A pA - faceAtoms B pB = t • (normalAtom x + normalAtom y - normalAtom (x+y))

private theorem atom_unit (u : Sphere (m+2)) : normalAtom u.val = Finsupp.single u 1 := by
  have nu := mem_sphere_zero_iff_norm.mp u.property
  have nz : u.val ≠ 0 := by rintro h; simp [h] at nu
  have e : unitDirection u.val nz = u := Subtype.ext (NormedSpace.normalize_eq_self_of_norm_eq_one nu)
  simp [normalAtom,nz,e,nu]

private theorem includeBody_continuous {n d : ℕ} (S : Submodule ℝ (Space n)) (s : Module.finrank ℝ S = d) :
    Continuous (includeBody S s) := by
  apply Isometry.continuous
  apply Isometry.of_dist_eq
  intro K L
  rw [← ConvexBody.hausdorffDist_coe,← ConvexBody.hausdorffDist_coe]
  exact Metric.hausdorffDist_image (includeCoordinates S s).isometry

/-- Once every two-direction defect is realized, monotonicity produces a composite body.
The identity has its factorial normalization and holds for all compact convex intrinsic tests. -/
theorem composite_body_of_defect_comparisons (comp : HasDefectComparisons m)
    (S : Submodule ℝ (Space (q+(m+1)+1))) (s : Module.finrank ℝ S = m+2)
    (c : Module.finrank ℝ Sᗮ = q) (B : Fin q → Body (q+(m+1)+1)) (X : Body (q+(m+1)+1)) :
    ∃ Q : Body (m+2), ∀ A : Fin (m+1) → Body (m+2),
      ((q+(m+1)+1).factorial : ℝ) * mixedVolume (Fin.cons X (Fin.append B (includeBody S s ∘ A))) =
        ((m+2).factorial : ℝ) * mixedVolume (Fin.cons Q A) := by
  classical
  obtain ⟨L,hl⟩ := exists_composite_functional S s c B X
  let D : (Fin (m+1) → Body (m+2)) → Fin (q+(m+1)+1) → Body (q+(m+1)+1) :=
    fun A => Fin.cons X (Fin.append B (includeBody S s ∘ A))
  let N : ℝ := ((q+(m+1)+1).factorial : ℝ) / ((m+1).factorial : ℝ)
  have hn : 0 < N := by dsimp [N]; positivity
  let F := fun x : Space (m+2) => N * L (normalAtom x)
  have hom (a : ℝ) (ha : 0 ≤ a) (x : Space (m+2)) : F (a • x) = a * F x := by
    simp [F,normalAtom_smul x ha,mul_left_comm]
  have sub (x y : Space (m+2)) (hxy : LinearIndependent ℝ ![x,y]) : F (x+y) ≤ F x + F y := by
    obtain ⟨t,ht,A,E,pA,pE,inc,eq⟩ := comp x y hxy
    have mono : mixedVolume (D E) ≤ mixedVolume (D A) := by
      apply mixedVolume_monotone
      intro j
      refine Fin.cases Subset.rfl (fun j => ?_) j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [D,Fin.cons_succ,Fin.append_left]
        exact Subset.rfl
      · simp only [D,Fin.cons_succ,Fin.append_right,Function.comp_apply]
        exact Set.image_mono (inc i)
    have val := congrArg L eq
    simp only [map_add,map_sub,map_smul,smul_eq_mul,hl] at val
    have pos : 0 ≤ L (normalAtom x) + L (normalAtom y) - L (normalAtom (x+y)) :=
      nonneg_of_mul_nonneg_right (val ▸ sub_nonneg.mpr mono) ht
    dsimp only [F]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp pos) hn.le
  obtain ⟨Q,hQ⟩ := body_of_sublinear F hom (subadditive_of_independent_pairs F hom sub)
  refine ⟨Q,?_⟩
  have id : atomTest Q = N • L := by
    apply Finsupp.lhom_ext
    intro u b
    have e : h Q u.val = N * L (Finsupp.single u 1) := by
      rw [hQ]; change N * L (normalAtom u.val) = _; rw [atom_unit]
    have single : Finsupp.single u b = b • (Finsupp.single u (1 : ℝ)) := by simp [Finsupp.smul_single]
    rw [single,map_smul,map_smul]
    simp only [atomTest,Finsupp.linearCombination_single,LinearMap.smul_apply,smul_eq_mul,e,one_mul]
  let P := Set.univ.pi (fun _ : Fin (m+1) => {K : Body (m+2) | IsPolytope K})
  have all : Dense P := dense_pi _ (fun _ _ => dense_polytopes _)
  have continuous_D : Continuous D := by
    apply Continuous.finCons continuous_const
    have ci : Continuous fun A : Fin (m+1) → Body (m+2) => includeBody S s ∘ A :=
      continuous_pi fun i => (includeBody_continuous S s).comp (continuous_apply i)
    exact (Fin.continuous_append q (m+1)).comp (continuous_const.prodMk ci)
  have on : EqOn (fun A => ((q+(m+1)+1).factorial : ℝ) * mixedVolume (D A))
      (fun A => ((m+2).factorial : ℝ) * mixedVolume (Fin.cons Q A)) P := by
    intro A p
    let hp := fun i => p i trivial
    have test := faceAtoms_test A hp Q
    change atomTest Q (faceAtoms A hp) = _ at test
    rw [id,LinearMap.smul_apply,hl,smul_eq_mul] at test
    change N * mixedVolume (D A) = _ at test
    dsimp [N] at test
    rw [Nat.factorial_succ (m+1), Nat.cast_mul]
    field_simp at test
    push_cast at test ⊢
    linarith only [test]
  exact fun A => on.closure (continuous_const.mul ((continuous_mixedVolume _).comp continuous_D))
    (continuous_const.mul ((continuous_mixedVolume _).comp (continuous_const.finCons continuous_id))) (all A)

/-- The same triangle tests determine an arbitrary convex body up to translation when all of its
one-slot mixed-volume pairings agree. -/
theorem translate_of_all_pairings (comp : HasDefectComparisons m) (K Q : Body (m+2))
    (eq : ∀ A : Fin (m+1) → Body (m+2), mixedVolume (Fin.cons K A) = mixedVolume (Fin.cons Q A)) :
    ∃ z : Space (m+2), K = Q + pointBody z := by
  let G := atomTest K - atomTest Q
  let f (x : Space (m+2)) := G (normalAtom x)
  have val (x : Space (m+2)) : f x = h K x - h Q x := by simp [f,G,atomTest_normalAtom]
  have hom (a : ℝ) (ha : 0 ≤ a) (x : Space (m+2)) : f (a • x) = a*f x := by
    simp [f,normalAtom_smul x ha]
  have homNeg (a : ℝ) (ha : 0 ≤ a) (x : Space (m+2)) : -f (a • x) = a*(-f x) := by
    rw [hom a ha]; ring
  have zero (A : Fin (m+1) → Body (m+2)) (ha : ∀ i, IsPolytope (A i)) : G (faceAtoms A ha) = 0 := by
    simp only [G,LinearMap.sub_apply,atomTest]
    rw [faceAtoms_test A ha K,faceAtoms_test A ha Q,eq,sub_self]
  have line (x y : Space (m+2)) (ind : LinearIndependent ℝ ![x,y]) : f (x+y) = f x + f y := by
    obtain ⟨t,ht,A,B,pa,pb,_,h⟩ := comp x y ind
    have e := congrArg G h
    simp only [map_sub,map_add,map_smul,smul_eq_mul,zero,sub_self] at e
    exact (sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left ht.ne')).symm
  have add (x y : Space (m+2)) : f (x+y) = f x + f y := by
    refine le_antisymm (subadditive_of_independent_pairs f hom (fun v w hi => (line v w hi).le) x y) ?_
    have lower := subadditive_of_independent_pairs (fun v => -f v) homNeg
      (fun v w hi => by rw [line v w hi]; simp) x y
    linarith
  have f0 : f 0 = 0 := by simpa using hom 0 le_rfl 0
  have neg (x : Space (m+2)) : f (-x) = -f x := by
    have e := add x (-x)
    rw [add_neg_cancel,f0] at e
    linarith
  let l : Space (m+2) →ₗ[ℝ] ℝ :=
    { toFun := f, map_add' := add, map_smul' := fun a x => by
        change f (a • x) = a * f x
        by_cases ha : 0 ≤ a
        · exact hom _ ha _
        · have e := hom (-a) (by linarith) x
          rw [neg_smul,neg] at e
          linarith }
  let z := (InnerProductSpace.toDual ℝ (Space (m+2))).symm l.toContinuousLinearMap
  have pair (x : Space (m+2)) : ⟪x,z⟫ = f x := (real_inner_comm _ _).trans
    (InnerProductSpace.toDual_symm_apply (x:=x) (y:=l.toContinuousLinearMap))
  refine ⟨z,support_injective (funext fun l' => ?_)⟩
  let v := (InnerProductSpace.toDual ℝ (Space (m+2))).symm l'
  have lv : innerSL ℝ v = l' := ContinuousLinearMap.ext fun x =>
    InnerProductSpace.toDual_symm_apply (x:=x) (y:=l')
  rw [← lv]
  change h K v = h (Q + pointBody z) v
  rw [h_add,h_point,pair,val]
  ring

end AFEquality.SubspaceProduct
