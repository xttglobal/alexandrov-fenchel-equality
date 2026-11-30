/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BlockProjection
import AFEquality.IntrinsicLift
import AFEquality.SubcriticalReduction
import AFEquality.CriticalBlockGeometry

/-! The normalized projection is the identity on its own block and kills the other balanced blocks. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
variable {n q d b p : ℕ}

private theorem included_direction_le (S : Submodule ℝ (Space n)) (s : Module.finrank ℝ S = d)
    (U : Body d) : (affineSpan ℝ (includeBody S s U : Set (Space n))).direction ≤ S := by
  have contained : (includeBody S s U : Set (Space n)) ⊆ (S : Set (Space n)) := by
    rintro _ ⟨x,_,rfl⟩
    exact (((stdOrthonormalBasis ℝ S).reindex (finCongr s)).repr.symm x).property
  exact (AffineSubspace.direction_le (affineSpan_le_of_subset_coe (s₁:=S.toAffineSubspace) contained)).trans_eq
    S.toAffineSubspace_direction

/-- The arbitrary-ambient product formula with a distinguished first test in the
block, and otherwise any ordering of the complement and of the rest of the block. -/
theorem included_test_factor (hn : n+1=q+(d+1)) (S : Submodule ℝ (Space (n+1)))
    (s : Module.finrank ℝ S = d+1) (c : Module.finrank ℝ Sᗮ = q)
    (U : Body (d+1)) (A : Fin d → Body (d+1)) (B : Fin q → Body (n+1)) (D : Fin n → Body (n+1))
    (perm : (List.ofFn D).Perm (List.ofFn B ++ List.ofFn (includeBody S s ∘ A))) :
    ((n+1).choose (d+1) : ℝ) * mixedVolume (Fin.cons (includeBody S s U) D) =
      mixedVolume (Fin.cons U A) * mixedVolume (orthogonalBody Sᗮ c ∘ B) := by
  let E : Fin (d+1) → Body (n+1) := Fin.cons (includeBody S s U) (includeBody S s ∘ A)
  have dirs (i : Fin (d+1)) : (affineSpan ℝ (E i : Set (Space (n+1)))).direction ≤ S :=
    Fin.cases (included_direction_le S s U) (fun j => included_direction_le S s (A j)) i
  have combined : (List.ofFn (Fin.cons (includeBody S s U) D : Fin (n+1) → Body (n+1))).Perm
      (List.ofFn B ++ List.ofFn E) := by
    simp only [E,List.ofFn_cons]
    exact (perm.cons _).trans List.perm_middle.symm
  have factor := mixedVolume_of_partition hn S s c _ E B dirs combined
  have proj : orthogonalBody S s ∘ E = Fin.cons U A := by
    funext i
    exact Fin.cases (project_includeBody S s U) (fun j => project_includeBody S s (A j)) i
  rwa [proj] at factor

variable (S : Submodule ℝ (Space (q+d+1))) (s : Module.finrank ℝ S = d+1)
    (c : Module.finrank ℝ Sᗮ = q) (B : Fin q → Body (q+d+1))

def blockNormalization : ℝ := (q.factorial : ℝ) * mixedVolume (orthogonalBody Sᗮ c ∘ B)

/-- The normalization in the defining identity of the block projection
is strictly positive for every critical block of the original
arbitrary-body collection. -/
theorem critical_block_normalization_positive {k : ℕ} (C : Fin k → Body (k+2)) (I : Finset (Fin k))
    (crit : CriticalCollection C) (r : collectionRank C I = I.card+1) :
    let F := collectionSpan C I
    let π := orthogonalBody Fᗮ (critical_complement_dimension C I r)
    0 < ((Iᶜ.card+1).factorial : ℝ) * mixedVolume (Fin.cons (π (ballBody _)) (π ∘ C ∘ Iᶜ.orderEmbOfFin rfl)) := by
  exact mul_pos (by positivity) (critical_block_nondegeneracy C I crit r).1

private theorem normalized_factor (N E n₀ d₀ Q k v x y u w : ℝ) (den : E*(Q*v) ≠ 0)
    (fac : k*Q*(d₀*E) = n₀*N) (hx : k*x = u*v) (hy : k*y = w*v) :
    N/(E*(Q*v))*n₀*(x-y) = d₀*(u-w) := by
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_iff den]
  calc
    N*n₀*(x-y) = (k*Q*(d₀*E))*(x-y) := by rw [fac]; ring
    _ = (d₀*E*Q)*(k*x-k*y) := by ring
    _ = _ := by rw [hx,hy]; ring

/-- The block projection is a retraction of the lift, on arbitrary intrinsic support differences. -/
theorem blockProjection_retract (pos : 0 < blockNormalization S c B) (U W : Body (d+1)) :
    blockProjection S s c B pos (asDifference (includeBody S s U) (includeBody S s W)) =
      (LinearMap.ker (shapeTests d)).mkQ (asDifference U W) := by
  apply (blockProjection_eq_iff ..).mpr
  intro A
  let D := Fin.append B (includeBody S s ∘ A)
  have perm : (List.ofFn D).Perm (List.ofFn B ++ List.ofFn (includeBody S s ∘ A)) := by
    simp [D,List.ofFn_fin_append]
  have hu := included_test_factor (by omega : q+d+1=q+(d+1)) S s c U A B D perm
  have hw := included_test_factor (by omega : q+d+1=q+(d+1)) S s c W A B D perm
  rw [blockTrace_difference,shapeTests_difference]
  let v := mixedVolume (orthogonalBody Sᗮ c ∘ B)
  have norm : blockNormalization S c B = (q.factorial : ℝ)*v := rfl
  have fac : (((q+d+1).choose (d+1) : ℕ):ℝ) * (q.factorial:ℝ) * ((d+1).factorial:ℝ) =
      ((q+d+1).factorial:ℝ) := by exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial q (d+1)
  simp only [Nat.factorial_succ,Nat.cast_mul] at fac
  rw [norm] at pos ⊢
  apply normalized_factor _ _ _ _ _ _ _ _ _ _ _ (mul_ne_zero (by positivity) pos.ne') fac hu hw

/-- The background contains a second intrinsic block. Any difference
whose integral against that block vanishes projects to zero on the first block,
even as the test tuple in the first block varies. -/
theorem blockProjection_other_balanced {γ : ℝ} (hg : 0 < γ)
    (F : Submodule ℝ (Space (q+d+1))) (r : Module.finrank ℝ F = b+1)
    (T : Fin b → Body (b+1)) (C : Fin p → Body (q+d+1))
    (arrange : (List.ofFn B).Perm (List.ofFn C ++ List.ofFn (includeBody F r ∘ T)))
    (U W : Body (b+1)) (balanced : (∫ u, sphereSupport U u ∂(mixedAreaMeasure T)) =
      ∫ u, sphereSupport W u ∂(mixedAreaMeasure T)) :
    blockProjection S s c B hg (asDifference (includeBody F r U) (includeBody F r W)) = 0 := by
  have count : q = p+b := by simpa using arrange.length_eq
  have dim : q+d+1 = (p+d)+(b+1) := by omega
  have cr : Module.finrank ℝ Fᗮ = p+d := by
    have h := F.finrank_add_finrank_orthogonal
    simp only [r,finrank_euclideanSpace,Fintype.card_fin] at h
    omega
  have hp : 0 < ((q+d+1).choose (b+1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show b+1 ≤ q+d+1 by omega)
  rw [(mixedAreaMeasure_represents T).2,(mixedAreaMeasure_represents T).2] at balanced
  have innerEq := mul_left_cancel₀ (show ((b+1:ℕ):ℝ) ≠ 0 by positivity) balanced
  rw [← (LinearMap.ker (shapeTests d)).mkQ.map_zero]
  apply (blockProjection_eq_iff ..).mpr
  intro A
  let D := Fin.append B (includeBody S s ∘ A)
  let Y := Fin.append C (includeBody S s ∘ A)
  have perm : (List.ofFn D).Perm (List.ofFn Y ++ List.ofFn (includeBody F r ∘ T)) := by
    simp only [D,Y,List.ofFn_fin_append]
    apply (arrange.append_right _).trans
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=List.ofFn (includeBody F r ∘ T))
      (l₂:=List.ofFn (includeBody S s ∘ A))).append_left (List.ofFn C)
  have u := included_test_factor dim F r cr U T Y D perm
  have w := included_test_factor dim F r cr W T Y D perm
  rw [innerEq] at u
  have eq := mul_left_cancel₀ hp.ne' (u.trans w.symm)
  rw [blockTrace_difference,map_zero]
  change _ * (_ - _) = (0:ℝ)
  rw [show mixedVolume (Fin.cons (includeBody F r U) (Fin.append B (includeBody S s ∘ A))) = _ from eq,sub_self,mul_zero]

/-- The projection composed with its own intrinsic lift is the quotient map. -/
theorem projection_lift_self (pos : 0 < blockNormalization S c B) (f : differenceSpace (d+1)) :
    blockProjection S s c B pos (intrinsicLift S s f) = (LinearMap.ker (shapeTests d)).mkQ f := by
  obtain ⟨U,W,rep⟩ := f.property
  rw [show f = asDifference U W from Subtype.ext rep,intrinsicLift_difference]
  exact blockProjection_retract S s c B pos U W

/-- The projection composed with another block's lift vanishes on its centered subspace. -/
theorem projection_lift_other {γ : ℝ} (hg : 0 < γ)
    (F : Submodule ℝ (Space (q+d+1))) (r : Module.finrank ℝ F = b+1)
    (T : Fin b → Body (b+1)) (C : Fin p → Body (q+d+1))
    (arrange : (List.ofFn B).Perm (List.ofFn C ++ List.ofFn (includeBody F r ∘ T)))
    (f : differenceSpace (b+1)) (zero : (∫ u, f.val u ∂(mixedAreaMeasure T)) = 0) :
    blockProjection S s c B hg (intrinsicLift F r f) = 0 := by
  obtain ⟨U,W,rep⟩ := f.property
  rw [show f = asDifference U W from Subtype.ext rep,intrinsicLift_difference]
  apply blockProjection_other_balanced S s c B hg F r T C arrange
  change sphereIntegralMap (mixedAreaMeasure T) f.val = 0 at zero
  rw [rep,map_sub,sub_eq_zero] at zero
  exact zero

end AFEquality.SubspaceProduct
