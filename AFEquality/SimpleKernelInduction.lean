/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ProjectedPencils
import AFEquality.PlanarRigidity

noncomputable section
namespace AFEquality.FacetMatrix.SimpleFacetChart
open Set Matrix MeasureTheory
open scoped Pointwise RealInnerProductSpace Matrix NNReal
universe v

/-- Global translation rigidity on a common simple normal fan. Each reference
contains a positive copy of the chart polytope as a Minkowski summand;
the two test bodies and the complements may have coarser normal fans. -/
theorem translate_of_equal_pairings (m : ℕ) : ∀ {ι : Type v} [Fintype ι] [DecidableEq ι]
    (A : SimpleFacetChart (m+2) ι) (C : Fin m → Body (m+2)) (P Q : Body (m+2)),
    (∀ j, A.positivePencil (C j)) → IsPolytope P → IsPolytope Q →
    faceRefines A.body P → faceRefines A.body Q →
    (∀ T, afVolume T P C = afVolume T Q C) → ∃ z, P = Q+pointBody z := by
  classical
  induction m with
  | zero =>
    intro ι ft de A C P Q _ pP pQ rP rQ null
    letI := A.labels_nonempty
    exact A.planar_translate P Q C pP pQ rP rQ null
  | succ m ih =>
    intro ι ft de A C P Q pens pP pQ rP rQ null
    letI := A.labels_nonempty
    let D := Fin.tail C
    have split : Fin.cons (C 0) D = C := Fin.cons_self_tail _
    have Dpen (j : Fin m) : A.positivePencil (D j) := pens j.succ
    obtain ⟨r,B₀,hr,pB₀,rB₀,e₀⟩ := pens 0
    obtain ⟨x,hx⟩ := B₀.nonempty
    let B := B₀ + pointBody (-x)
    let H := C 0 + pointBody (-x)
    have pB : IsPolytope B := pB₀.add (isPolytope_pointBody _)
    have rB : faceRefines A.body B := rB₀.add (faceRefines_pointBody _ _)
    have eqH : H = B+r • A.body := by dsimp only [H,B]; rw [e₀]; abel
    have penH : A.positivePencil H := ⟨r,B,hr,pB,rB,eqH⟩
    have rH := A.positivePencil_coarser penH
    have cen : (0 : Space (m+3)) ∈ interior (H : Set _) := by
      have mem : (0 : Space (m+3)) ∈ B := ⟨x,hx,-x,rfl,add_neg_cancel _⟩
      rw [eqH]
      simpa using mem_interior_body_add B (r • A.body) mem (smul_body_centered _ A.centered hr)
    have trans (S T : Body (m+3)) : afVolume S T (Fin.cons H D) = afVolume S T C := by
      rw [swap_first_third]
      change afVolume (C 0 + pointBody (-x)) T (Fin.cons S D) = _
      rw [afVolume_translate,swap_first_third,split]
    obtain ⟨X,t,pX,rX,ht,coords⟩ := A.signed_pencil H B pB rB hr eqH (A.heights P - A.heights Q)
    have sumEq : P+t • H = Q+X := by
      apply eq_of_support_on_simple_fan A.body _ _ (fun j => (A.normal j).val) (A.heights A.body)
        A.present (fun v hv => (A.simple v hv).1) (rP.add (rH.smul ht.le)) (rQ.add rX)
      intro j _
      have eq := coords j
      change h X (A.normal j).val-t*h H (A.normal j).val =
        h P (A.normal j).val - h Q (A.normal j).val at eq
      rw [h_add,h_add,h_smul ht.le]
      linarith only [eq]
    have signedNull (T) : afVolume T X (Fin.cons H D) = t*afVolume T H (Fin.cons H D) :=
      (pairings_of_signed_sum P Q H X _ ht.le sumEq T).mp (by rw [trans,trans,null])
    have descend := A.projected_scaled_pairings H X D (A.positivePencil_poly penH) pX
      (fun j => A.positivePencil_poly (Dpen j)) rH rX (fun j => A.positivePencil_coarser (Dpen j))
      cen t ht signedNull (A.positivePencil_facets H D penH Dpen)
    apply A.translate_of_projected_translates P Q rP rQ
    intro i
    let u := A.normal i
    obtain ⟨z,κ,ft',de',F,eqF⟩ := A.projected_chart i
    letI : Fintype κ := ft'
    letI : DecidableEq κ := de'
    let π := fun (Y : Body (m+3)) => projectedFace Y u
    have refF : faceRefines F.body (π A.body) := eqF ▸ faceRefines.left _ _
    apply ih F (fun j => π (D j)) (π P) (π Q) (fun j => A.projected_pencil (Dpen j) u z F eqF)
      (projectedFace_isPolytope pP _) (projectedFace_isPolytope pQ _)
      (refF.trans (A.projected_coarser P rP u)) (refF.trans (A.projected_coarser Q rQ u))
    intro T
    have pr := congrArg π sumEq
    change projectedFace (P+t • H) u = projectedFace (Q+X) u at pr
    rw [projectedFace_add P (t • H),projectedFace_smul H u ht,projectedFace_add Q X] at pr
    exact (pairings_of_signed_sum (π P) (π Q) (π H) (π X) _ ht.le pr T).mpr (descend i T)

end AFEquality.FacetMatrix.SimpleFacetChart
