/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BlockTraceTransfer
import AFEquality.CriticalShaft
import AFEquality.ProjectedBlockLifts

/-! Fixing the other critical summands using a single reference slice. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory FacetMatrix.SimpleFacetChart
open scoped RealInnerProductSpace
variable {k : ℕ}

def offBlockSum {C : Fin k → Body (k+2)} (G : BlockIndex C) (g : (I : BlockIndex C) → BalancedBlock I)
    (x : Space (k+2)) := ∑ I ∈ Finset.univ.erase G, (g I).eval x

theorem split_block_sum {C : Fin k → Body (k+2)} (G : BlockIndex C) (g : (I : BlockIndex C) → BalancedBlock I)
    (x : Space (k+2)) : offBlockSum G g x + (g G).eval x = ∑ I, (g I).eval x :=
  Finset.sum_erase_add Finset.univ _ (Finset.mem_univ G)

/-- After subtracting the anchor translation and every other anchor block,
the entire slice difference is the support difference of two bodies in the
distinguished subspace. -/
theorem critical_slice_comparison (H : Body (k+3)) (D : Fin k → Body (k+3))
    (hc : CriticalCollection (Fin.cons H D)) (G : BlockIndex (Fin.cons H D)) (head : 0 ∈ G.val)
    (f : Sphere (k+3) → ℝ) (u v : Sphere (k+3))
    (hu : u.val ∈ (affineSpan ℝ (H : Set (Space (k+3)))).direction)
    (hv : v.val ∈ (affineSpan ℝ (H : Set (Space (k+3)))).direction)
    (t s : Space (k+3)) (g b : (I : BlockIndex (Fin.cons H D)) → BalancedBlock I)
    (thisSlice : ∀ x ∈ (quadraticArea D (segmentBody 0 u.val) (ballBody _)).support,
      f x=⟪x.val,t⟫+∑ I, (g I).eval x.val)
    (anchor : ∀ x ∈ (quadraticArea D (segmentBody 0 v.val) (ballBody _)).support,
      f x=⟪x.val,s⟫+∑ I, (b I).eval x.val) :
    ∃ M N : Body (G.val.card+1), ∀ x ∈ (quadraticArea D (segmentBody 0 u.val) (ballBody _)).support,
      f x-⟪x.val,s⟫-offBlockSum G b x.val = h (G.embed M) x.val - h (G.embed N) x.val := by
  classical
  let C : Fin (k+1) → Body (k+3) := Fin.cons H D
  let W := Finset.univ.erase G
  let diff := fun I => (g I).sub (b I)
  let slice := fun w : Sphere (k+3) => (quadraticArea D (segmentBody 0 w.val) (ballBody _)).support
  have incl w hw := common_support_subset_segment H D hc G head w hw
  have sub (x : Space (k+3)) : ∑ I ∈ W, (diff I).eval x=offBlockSum G g x-offBlockSum G b x := by
    simp only [diff,BalancedBlock.sub_eval,Finset.sum_sub_distrib,W,offBlockSum]
  have joint (x : Sphere (k+3)) (hx : x ∈ G.commonSupport) :
      ⟪x.val,t-s⟫+∑ I ∈ W, (diff I).eval x.val=0 := by
    have a := thisSlice x (incl u hu hx)
    have h := anchor x (incl v hv hx)
    rw [← split_block_sum G g,(g G).zero_on_own_common_support hc hx,add_zero] at a
    rw [← split_block_sum G b,(b G).zero_on_own_common_support hc hx,add_zero] at h
    rw [inner_sub_right,sub]
    linarith
  have vector (I : BlockIndex C) : ∃ y : Space (I.val.card+1), I ∈ W → ∀ z ∈ (mixedAreaMeasure I.references).toMeasure.support,
      sphereSupport (diff I).P z - sphereSupport (diff I).Q z=⟪z.val,y⟫ := by
    by_cases h : I ∈ W
    · obtain ⟨a,p⟩ := decouple_on_maximal_block C hc G W (t-s) diff joint I h (Finset.ne_of_mem_erase h)
      exact ⟨a,fun _ => p⟩
    · exact ⟨0,fun p => (h p).elim⟩
  choose a law using vector
  let inclA := fun I : BlockIndex C => includeCoordinates (collectionSpan C I.val) I.property.2.1 (a I)
  let A := t-s+∑ I ∈ W, inclA I
  have sum_eq (F : Fin (k+1) → Body (k+3)) (X : Body (k+3)) (same : ∀ I ∈ W, ∀ j ∈ I.val, F j=C j)
      (x : Sphere (k+3)) (hx : x ∈ (mixedAreaMeasure (Fin.cons X F)).toMeasure.support) :
      ∑ I ∈ W, (diff I).eval x.val=⟪x.val,∑ I ∈ W, inclA I⟫ := by
    rw [inner_sum]
    exact Finset.sum_congr rfl (fun I hI => transfer_linear_unchanged_block C I (diff I) (a I) (law I hI) F X (same I hI) x hx)
  have mem : A ∈ collectionSpan C G.val := G.perpendicular_common_support hc A (fun x hx => by
    have z := joint x hx
    rw [sum_eq C G.body (fun _ _ _ _ => rfl) x hx] at z
    simpa [A,inner_add_right] using z)
  let S := collectionSpan C G.val
  let d := G.property.2.1
  let y := orthogonalCoordinates S d A
  refine ⟨(g G).P+pointBody y,(g G).Q,fun x hx => ?_⟩
  have aeq : A=includeCoordinates S d y := (include_project_of_mem S d mem).symm
  have lform : ⟪x.val,A⟫=⟪orthogonalCoordinates S d x.val,y⟫ := by
    rw [aeq,real_inner_comm,inner_include,real_inner_comm]
  let R : Fin (k+1) → Body (k+3) := Fin.cons (ballBody _) D
  have same (I : BlockIndex C) (hI : I ∈ W) (j : Fin (k+1)) (hj : j ∈ I.val) :
      R j = C j := by
    have sep := maximalCriticalSets_disjoint hc I.property G.property (fun eq => Finset.ne_of_mem_erase hI (Subtype.ext eq))
    cases j using Fin.cases with
    | zero => exact (Finset.disjoint_left.mp sep hj head).elim
    | succ j => rfl
  have es := sum_eq R (segmentBody 0 u.val) same x hx
  rw [sub] at es
  have val := thisSlice x hx
  rw [← split_block_sum G g] at val
  have linA : ⟪x.val,A⟫ = ⟪x.val,t⟫-⟪x.val,s⟫+⟪x.val,∑ I ∈ W, inclA I⟫ := by simp [A,inner_add_right,inner_sub_right]
  have endval : h (G.embed ((g G).P+pointBody y)) x.val-h (G.embed (g G).Q) x.val =
      (g G).eval x.val+⟪x.val,A⟫ := by
    change h (includeBody S d ((g G).P+pointBody y)) x.val - h (includeBody S d (g G).Q) x.val =
      (h (includeBody S d (g G).P) x.val-h (includeBody S d (g G).Q) x.val)+_
    rw [h_includeBody,h_includeBody,h_includeBody,h_add,h_point,lform]
    ring
  rw [endval]
  linarith

end AFEquality.SubspaceProduct
