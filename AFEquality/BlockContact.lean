/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BlockContactMeasure
import AFEquality.BlockProjection
import AFEquality.SignedInequality

/-! A block can be replaced by a body with a smaller intrinsic area
support while preserving the ambient mixed-area kernel. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory

private theorem perm_mixed_value {n : ℕ} (F G : Fin n → Body n) (order : (List.ofFn F).Perm (List.ofFn G)) :
    mixedVolume F = mixedVolume G :=
  congrArg (fun v : ℝ => v / (n.factorial : ℝ)) (congrFun (volumeDifferences_perm order) 0)

private theorem reordered_composite {n q d : ℕ} (count : n=q+d) (S : Submodule ℝ (Space (n+1)))
    (s : Module.finrank ℝ S = d+1) (c : Module.finrank ℝ Sᗮ = q) (R : Fin q → Body (n+1))
    (X : Body (n+1)) (F : (Fin d → Body (d+1)) → Fin n → Body (n+1))
    (order : ∀ A, (List.ofFn (F A)).Perm (List.ofFn R ++ List.ofFn (includeBody S s ∘ A))) :
    ∃ Y : Body (d+1), ∀ A, ((n+1).factorial : ℝ) * mixedVolume (Fin.cons X (F A)) =
      ((d+1).factorial : ℝ) * mixedVolume (Fin.cons Y A) := by
  subst n
  obtain ⟨Y,val,_⟩ := composite_body S s c R X
  refine ⟨Y,fun A => ?_⟩
  rw [←val A]
  congr 1
  apply perm_mixed_value
  simpa only [List.ofFn_cons,List.ofFn_fin_append] using (order A).cons X

/-- The contact step of a block replacement, in arbitrary ambient
indexing. The primitive pairing with the ball is assumed for all
intrinsic test tuples, as supplied by a zero block projection. The
original and replacement measures may be mutually singular. Only
inclusion of their topological supports is used. -/
theorem replace_block_preserves_kernel {k q d : ℕ} (count : k=q+(d+1))
    (S : Submodule ℝ (Space (k+2))) (s : Module.finrank ℝ S = d+2)
    (c : Module.finrank ℝ Sᗮ = q+1) (R : Fin q → Body (k+2))
    (C : (Fin (d+1) → Body (d+2)) → Fin k → Body (k+2))
    (order : ∀ A, (List.ofFn (C A)).Perm (List.ofFn R ++ List.ofFn (includeBody S s ∘ A)))
    (P Q : Body (k+2)) (old new : Fin (d+1) → Body (d+2))
    (span : spanningSpherical (mixedAreaMeasure old).toMeasure)
    (sub : (mixedAreaMeasure new).toMeasure.support ⊆ (mixedAreaMeasure old).toMeasure.support)
    (primitive : ∀ A, afVolume P (ballBody _) (C A) = afVolume Q (ballBody _) (C A))
    (positive : ∀ A : Body (d+2), (0 : Space (d+2)) ∈ interior (A : Set _) →
      0 < afVolume (ballBody _) (ballBody _) (C (fun _ => A)))
    (oldPos : 0 < afVolume (ballBody _) (ballBody _) (C old))
    (newPos : 0 < afVolume (ballBody _) (ballBody _) (C new))
    (kernel : (mixedAreaMeasure (Fin.cons P (C old))).toMeasure =
      (mixedAreaMeasure (Fin.cons Q (C old))).toMeasure) :
    (mixedAreaMeasure (Fin.cons P (C new))).toMeasure = (mixedAreaMeasure (Fin.cons Q (C new))).toMeasure := by
  have composite (X Y : Body (k+2)) : ∃ Z : Body (d+2), ∀ A,
      ((k+2).factorial : ℝ)*afVolume X Y (C A) =
        ((d+2).factorial : ℝ)*mixedVolume (Fin.cons Z A) := by
    apply reordered_composite (q:=q+1) (d:=d+1) (n:=k+1) (by omega) S s c (Fin.cons Y R) X
      (fun A => Fin.cons Y (C A))
    intro A
    simpa only [List.ofFn_cons,List.cons_append] using (order A).cons Y
  obtain ⟨U,uu⟩ := composite P P
  obtain ⟨V,vv⟩ := composite P Q
  obtain ⟨W,ww⟩ := composite Q Q
  let f : C(Sphere (d+2),ℝ) := sphereSupport U - (2:ℝ) • sphereSupport V + sphereSupport W
  let form (A) := afVolume P P (C A) - 2*afVolume P Q (C A) + afVolume Q Q (C A)
  let a := (d+2:ℝ)*((k+2).factorial:ℝ)/((d+2).factorial:ℝ)
  have ap : 0 < a := by dsimp [a]; positivity
  have eval (A) : (∫ u, f u ∂(mixedAreaMeasure A)) = a*form A := by
    change sphereIntegralMap (mixedAreaMeasure A) (sphereSupport U-(2:ℝ) • sphereSupport V+sphereSupport W) = _
    rw [map_add,map_sub,map_smul]
    change (∫ u, sphereSupport U u ∂(mixedAreaMeasure A))-2*(∫ u, sphereSupport V u ∂(mixedAreaMeasure A))+
      (∫ u, sphereSupport W u ∂(mixedAreaMeasure A)) = _
    rw [(mixedAreaMeasure_represents A).2 U,(mixedAreaMeasure_represents A).2 V,(mixedAreaMeasure_represents A).2 W]
    dsimp only [a,form]
    rw [div_mul_eq_mul_div,eq_div_iff (by positivity : ((d+2).factorial : ℝ) ≠ 0)]
    push_cast
    linear_combination -(d+2:ℝ)*(uu A)+2*(d+2:ℝ)*(vv A)-(d+2:ℝ)*(ww A)
  have oldZero : form old = 0 :=
    (primitive_signed_form_and_kernel (C old) P Q (ballBody _) oldPos (primitive old)).2.mpr kernel
  have ze : (∫ u, f u ∂(mixedAreaMeasure old)) = 0 := by rw [eval,oldZero,mul_zero]
  have upper (T : Body (d+2)) (ht : (0 : Space (d+2)) ∈ interior (T : Set _)) :
      (∫ u, f u ∂(mixedAreaMeasure (fun _ : Fin (d+1) => T))) ≤ 0 := by
    rw [eval]
    exact mul_nonpos_of_nonneg_of_nonpos ap.le
      (primitive_signed_form_and_kernel _ P Q (ballBody _) (positive T ht) (primitive _)).1
  have replacement := integral_zero_of_contact_support (mixedAreaMeasure old).toMeasure
    (mixedAreaMeasure new).toMeasure (mixedArea_centered old) span (mixedArea_centered new) sub f ze upper
  rw [eval] at replacement
  exact (primitive_signed_form_and_kernel (C new) P Q (ballBody _) newPos (primitive new)).2.mp
    ((mul_eq_zero.mp replacement).resolve_left ap.ne')

end AFEquality.SubspaceProduct
