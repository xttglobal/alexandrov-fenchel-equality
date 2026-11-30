/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FiniteBlockInterpolation
import AFEquality.BlockMeasureRelations
import AFEquality.SubcriticalReduction

/-! Intrinsic block tests for any family in a prescribed subspace, including
rank-deficient disk calibrations. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {q d : ℕ}

def blockArea (S : Submodule ℝ (Space (q+d+1))) (s : Module.finrank ℝ S = d+1)
    (B : Fin q → Body (q+d+1)) (A : Fin d → Body (d+1)) : FiniteMeasure (Sphere (q+d+1)) :=
  mixedAreaMeasure (Fin.append B (includeBody S s ∘ A))

theorem block_volume_test (S : Submodule ℝ (Space (q+d+1))) (s : Module.finrank ℝ S = d+1)
    (c : Module.finrank ℝ Sᗮ = q) (B : Fin q → Body (q+d+1)) (A : Fin d → Body (d+1))
    (M : Body (d+1)) :
    ((q+d+1).choose (d+1) : ℝ) *
        mixedVolume (Fin.cons (includeBody S s M) (Fin.append B (includeBody S s ∘ A))) =
      mixedVolume (Fin.cons M A) * mixedVolume (orthogonalBody Sᗮ c ∘ B) := by
  let inc := includeBody S s
  let E := inc ∘ Fin.cons M A
  have incl (P : Body (d+1)) : (inc P : Set (Space (q+d+1))) ⊆ S := by
    rintro _ ⟨z,_,rfl⟩
    exact (includeCoordinates_range S s).le ⟨z,rfl⟩
  have dir (j) : (affineSpan ℝ (E j : Set (Space (q+d+1)))).direction ≤ S :=
    (AffineSubspace.direction_le (affineSpan_le_of_subset_coe (s₁:=S.toAffineSubspace) (incl _))).trans_eq
      S.toAffineSubspace_direction
  have perm : (List.ofFn (Fin.cons (inc M) (Fin.append B (inc ∘ A)))).Perm
      (List.ofFn B ++ List.ofFn E) := by
    simp only [E,List.ofFn_cons,List.ofFn_fin_append,← List.map_ofFn,List.map_cons]
    exact List.perm_middle.symm
  have result := mixedVolume_of_partition (by omega : q+d+1=q+(d+1)) S s c _ E B dir perm
  have eq : orthogonalBody S s ∘ E = Fin.cons M A := funext fun j => project_includeBody S s _
  rw [eq] at result
  exact result

theorem block_test_eq_of_equal_means (S : Submodule ℝ (Space (q+d+1))) (s : Module.finrank ℝ S = d+1)
    (c : Module.finrank ℝ Sᗮ = q) (B : Fin q → Body (q+d+1)) (A : Fin d → Body (d+1))
    (M N : Body (d+1)) (bal : (∫ w, sphereSupport M w ∂(mixedAreaMeasure A)) =
      ∫ w, sphereSupport N w ∂(mixedAreaMeasure A)) :
    (∫ w, sphereSupport (includeBody S s M) w ∂(blockArea S s B A)) =
      ∫ w, sphereSupport (includeBody S s N) w ∂(blockArea S s B A) := by
  rw [(mixedAreaMeasure_represents _).2,(mixedAreaMeasure_represents _).2] at bal
  have bal := mul_left_cancel₀ (by positivity : ((d+1 : ℕ) : ℝ) ≠ 0) bal
  rw [blockArea,(mixedAreaMeasure_represents _).2,(mixedAreaMeasure_represents _).2]
  congr 1
  apply mul_left_cancel₀ (show ((q+d+1).choose (d+1) : ℝ) ≠ 0 by exact_mod_cast (Nat.choose_pos (by omega : d+1 ≤ q+d+1)).ne')
  rw [block_volume_test S s c B A M,block_volume_test S s c B A N,bal]

def positiveBlade (S : Submodule ℝ (Space (q+d+1))) (s : Module.finrank ℝ S = d+1)
    (z : Sphere (d+1)) : Set (Sphere (q+d+1)) :=
  {u | ∃ a : ℝ, 0 < a ∧ orthogonalCoordinates S s u.val = a • z.val}

/-- No positive ray over an omitted intrinsic atom belongs to the ambient
support. No condition on the joint span of the intrinsic bodies is needed. -/
theorem no_blade_outside_support (S : Submodule ℝ (Space (q+d+1))) (s : Module.finrank ℝ S = d+1)
    (c : Module.finrank ℝ Sᗮ = q) (B : Fin q → Body (q+d+1)) (A : Fin d → Body (d+1))
    (finite : (mixedAreaMeasure A).toMeasure.support.Finite) (z : Sphere (d+1)) (out : z ∉ (mixedAreaMeasure A).toMeasure.support) :
    Disjoint (positiveBlade S s z) (blockArea S s B A).toMeasure.support := by
  classical
  let F := finite.toFinset
  obtain ⟨P,Q,_,_,val⟩ := interpolate_finite_support_values (insert z F) (fun u => if u=z then 1 else 0)
  let H := hullPair P Q
  have agree : Set.EqOn (sphereSupport H) (sphereSupport Q) (mixedAreaMeasure A).toMeasure.support := by
    intro u hu
    have inF : u ∈ F := finite.mem_toFinset.mpr hu
    have off : u ≠ z := fun eq => out (eq ▸ hu)
    have eq := val u (Finset.mem_insert_of_mem inF)
    rw [if_neg off] at eq
    change h H u.val = h Q u.val
    rw [h_hullPair,show h P u.val = h Q u.val from sub_eq_zero.mp eq,max_self]
  have int := block_test_eq_of_equal_means S s c B A H Q
    (integral_congr_ae (Filter.mem_of_superset Measure.support_mem_ae (fun _ hu => agree hu)))
  let inc := includeBody S s
  let μ := (blockArea S s B A).toMeasure
  have integ (R : Body (d+1)) : Integrable (sphereSupport (inc R)) μ :=
    (sphereSupport (inc R)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have le (u : Sphere (q+d+1)) : sphereSupport (inc Q) u ≤ sphereSupport (inc H) u := by
    change h (includeBody S s Q) u.val ≤ h (includeBody S s H) u.val
    simp [h_includeBody,H,h_hullPair]
  have ae := (integral_eq_iff_of_ae_le (integ Q) (integ H) (Filter.Eventually.of_forall le)).mp int.symm
  have supp := Measure.support_subset_of_isClosed (isClosed_eq (sphereSupport (inc Q)).continuous
    (sphereSupport (inc H)).continuous) ae
  apply Set.disjoint_left.mpr
  rintro u ⟨a,pos,eq⟩ hu
  have atU : h (includeBody S s Q) u.val = h (includeBody S s H) u.val := supp hu
  rw [h_includeBody,h_includeBody,eq,h_smul_normal _ _ pos.le,h_smul_normal _ _ pos.le,h_hullPair] at atU
  have less : h P z.val ≤ h Q z.val := le_max_left _ _ |>.trans_eq (mul_left_cancel₀ pos.ne' atU).symm
  have diff := val z (Finset.mem_insert_self ..)
  simp only [if_pos rfl] at diff
  change h P z.val-h Q z.val = 1 at diff
  linarith

end AFEquality.SubspaceProduct
