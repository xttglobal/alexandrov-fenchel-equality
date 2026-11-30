/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChartAreaDomination
import AFEquality.GlobalDeletion
import AFEquality.DeletionMatrix
import AFEquality.VertexDeletion
import AFEquality.SignedFacetComparison

/-! The one-reference extension of a mixed-area null support difference. -/

noncomputable section
namespace AFEquality.FacetMatrix.SimpleFacetChart
open Set Matrix MeasureTheory
open scoped Matrix
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Given one distinguished reference H, extend the null difference off the
support of the ball mixed area measure so its signed square area with the
remaining references is a nonpositive measure. -/
theorem one_slot_area_extension (A : SimpleFacetChart (m+3) ι)
    (H : Body (m+3)) (D : Fin m → Body (m+3)) (hH : IsPolytope H) (hD : ∀ j, IsPolytope (D j))
    (rH : faceRefines A.body H) (rD : ∀ j, faceRefines A.body (D j))
    (critical : CriticalCollection (Fin.cons H D)) (P Q : Body (m+3))
    (null : ∀ T, afVolume T P (Fin.cons H D) = afVolume T Q (Fin.cons H D)) :
    ∃ X Y : Body (m+3), IsPolytope X ∧ IsPolytope Y ∧ faceRefines A.body X ∧ faceRefines A.body Y ∧
      (∀ T, afVolume T X (Fin.cons H D) = afVolume T Y (Fin.cons H D)) ∧
      EqOn (sphereSupport X - sphereSupport Y) (sphereSupport P - sphereSupport Q)
        (mixedAreaMeasure (Fin.cons (ballBody _) (Fin.cons H D))).toMeasure.support ∧
      quadraticArea D X X + quadraticArea D Y Y ≤ quadraticArea D X Y + quadraticArea D X Y := by
  classical
  obtain ⟨basis⟩ := A.exists_basis
  let R := A.body
  let M := A.mixedMatrix basis R D
  let N := A.mixedMatrix basis H D
  let C : Fin (m+1) → Body (m+3) := Fin.cons H D
  let z := A.heights P - A.heights Q
  have polC : ∀ j, IsPolytope (C j) := Fin.cases hH hD
  have refC : ∀ j, faceRefines R (C j) := Fin.cases rH rD
  obtain ⟨P',Q',pP',pQ',rP',rQ',coords',tests'⟩ := A.realize_null_difference C polC refC P Q null
  have ker : N *ᵥ z = 0 := by
    rw [← show A.heights P' - A.heights Q' = z from coords']
    exact (A.mixedMatrix_kernel_iff_area basis H D hH hD rH rD P' Q' pP' pQ' rP' rQ').mpr
      ((area_eq_iff_pairings P' Q' C).mpr tests')
  let I := Finset.univ.filter fun i => (M *ᵥ A.heights H) i = 0
  have inI (i : ι) : i ∈ I ↔ (M *ᵥ A.heights H) i = 0 := by simp [I]
  let U := A.normal
  have full (i : ι) : (interior (projectedFace R (U i) : Set (Space (m+2)))).Nonempty :=
    projectedFace_interior_of_simple R A.normal (A.heights R) A.present (fun x hx => (A.simple x hx).2) i rfl
  have mass (i : ι) : (M *ᵥ A.heights H) i = facePair D R H (U i)/(m+3:ℝ) := by
    rw [A.mixedMatrix_heights basis R D H rH i]
    unfold facetRow facePair
    rw [afVolume_comm]
  have massZero (i : ι) (hi : i ∈ I) : facePair D R H (U i) = 0 := by
    have hz := (inI i).mp hi
    rw [mass] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right (by positivity)
  have rowzero (i : ι) (hi : i ∈ I) (T : Body (m+3)) : facePair D T H (U i) = 0 := by
    apply le_antisymm ?_ (afVolume_nonneg_of_measure (mixedAreaMeasure_represents _) _)
    apply le_of_not_gt
    intro pos
    have p := full_first_preserves_positive (projectedFace T (U i)) (projectedFace R (U i))
      (Fin.cons (projectedFace H (U i)) (fun j => projectedFace (D j) (U i))) (full i) pos
    exact (massZero i hi).not_gt p
  have row (i : ι) (hi : i ∈ I) (j : ι) : N i j = 0 := by
    change facePair D (basis.body j) H (U i)/(m+3:ℝ) -
      basis.scale j*(facePair D R H (U i)/(m+3:ℝ)) = 0
    rw [rowzero i hi _,massZero i hi]
    simp
  have positive : 0 < afVolume H H (Fin.cons R D) := by
    rw [swap_first_third]
    simpa using deletion_test_pair_positive (Fin.cons H D) critical 0 R ⟨0,A.centered⟩
  obtain ⟨E,_,_,keeps,harmonic,_⟩ := global_deletion_extension M
    (A.mixedMatrix_symmetric basis R D A.poly hD (.refl _) rD)
    (fun _ _ ne => A.mixedMatrix_offdiag_nonnegative basis R D ne) I (M *ᵥ A.heights H)
    (fun i hi => (inI i).mp hi)
    (A.mixedMatrix_primitive_rigidity basis R D A.poly hD (.refl _) rD H hH rH positive)
    A.normal (A.mixedMatrix_translation basis R D)
  let w := E *ᵥ z
  have still : N *ᵥ w = 0 := by
    rw [← ker]
    funext i
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ I
    · have sym := A.mixedMatrix_symmetric basis H D hH hD rH rD
      have col : N i j = 0 := (sym.apply i j).symm.trans (row j hj i)
      simp [col]
    · exact congrArg (N i j * ·) (keeps z j hj)
  obtain ⟨X,a,ha,pX,rX,_,coords⟩ := signed_support_realization R
    (fun j => (U j).val) (A.heights R) A.height_pos A.present A.poly A.simple w
  let Y := a • R
  have pY : IsPolytope Y := A.poly.smul _
  have rY : faceRefines R Y := (faceRefines.refl R).smul ha.le
  have repr : w = A.heights X - A.heights Y := by
    funext i
    change w i = h X (U i).val - h (a • R) (U i).val
    rw [h_smul ha.le,coords i rfl]
    change w i = w i + a*A.heights R i - a*A.heights R i
    ring
  have tests : ∀ T, afVolume T X C = afVolume T Y C := (area_eq_iff_pairings X Y C).mp
    ((A.mixedMatrix_kernel_iff_area basis H D hH hD rH rD X Y pX pY rX rY).mp (repr ▸ still))
  refine ⟨X,Y,pX,pY,rX,rY,tests,?_,?_⟩
  · have sumNull (T : Body (m+3)) : afVolume T (X+Q) C = afVolume T (P+Y) C := by
      rw [afVolume_comm T,afVolume_comm T,afVolume_add_of_measure (mixedAreaMeasure_represents _) X Q,
        afVolume_add_of_measure (mixedAreaMeasure_represents _) P Y,afVolume_comm X T,afVolume_comm Q T,
        afVolume_comm P T,afVolume_comm Y T,tests T,null T,add_comm]
    have trace := A.agree_on_ball_support_of_visible C polC refC (X+Q) (P+Y) sumNull (by
      intro i W hp
      have active : i ∉ I := fun hi => hp ((facePair_eq_weight D W H (U i)).trans (rowzero i hi W))
      have val := (congrFun repr i).symm.trans (keeps z i active)
      change h X (U i).val - h Y (U i).val = h P (U i).val - h Q (U i).val at val
      rw [h_add,h_add]
      linarith only [val])
    intro u hu
    have eq := trace hu
    change h (X+Q) u.val = h (P+Y) u.val at eq
    rw [h_add,h_add] at eq
    change h X u.val - h Y u.val = h P u.val - h Q u.val
    linarith only [eq]
  · apply A.quadraticArea_le_of_facePair D hD rD X Y pX pY rX rY
    intro i
    have prim (L : Body (m+3)) (van : (A.mixedMatrix basis L D *ᵥ w) i = 0) :
        facePair D X L (U i) = facePair D Y L (U i) := by
      rw [repr,mulVec_sub,Pi.sub_apply,A.mixedMatrix_heights basis L D X rX i,
        A.mixedMatrix_heights basis L D Y rY i] at van
      exact (div_left_inj' (by positivity : (m+3:ℝ) ≠ 0)).mp (sub_eq_zero.mp van)
    by_cases hi : i ∈ I
    · exact primitive_nonpos_of_full _ _ _ _ (full i) (prim R (harmonic z i hi))
    · have hn : facePair D R H (U i) ≠ 0 := by
        intro hz
        apply hi
        exact (inI i).mpr (by rw [mass,hz,zero_div])
      have cross : 0 < facePair D H R (U i) := by
        rw [facePair,afVolume_comm]
        exact lt_of_le_of_ne (afVolume_nonneg_of_measure (mixedAreaMeasure_represents _) _) hn.symm
      exact primitive_nonpos_of_positive_cross _ _ _ _ _ cross (prim H (congrFun still i))

end AFEquality.FacetMatrix.SimpleFacetChart
