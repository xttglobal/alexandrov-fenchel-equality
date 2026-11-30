/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PositiveFacetMatrix
import AFEquality.SimpleFacetChart
import AFEquality.FacetConnectivity

noncomputable section
namespace AFEquality.FacetMatrix
open Set Matrix
open scoped Matrix Pointwise RealInnerProductSpace NNReal

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem swap_first_third (P Q H : Body (m+3)) (D : Fin m → Body (m+3)) :
    afVolume P Q (Fin.cons H D) = afVolume H Q (Fin.cons P D) := by
  unfold afVolume mixedVolume
  simp only [List.ofFn_cons]
  apply congrArg (fun r : ℝ => r / _)
  apply congrArg (fun f : Body (m+3) → ℝ => f 0)
  apply volumeDifferences_perm
  exact ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)).trans (List.Perm.swap _ _ _)

/-- The ordinary Alexandrov–Fenchel inequality in a realized simple support
chart follows from the ordinary inequality on the projected facets. -/
theorem af_on_simple_chart (A : SimpleFacetChart (m+3) ι)
    (H B : Body (m+3)) (D : Fin m → Body (m+3)) {r : ℝ} (hr : 0 < r)
    (hpencil : H = B+r • A.body) (polyB : IsPolytope B) (refB : faceRefines A.body B)
    (centerH : (0 : Space (m+3)) ∈ interior (H : Set _))
    (polyD : ∀ j, IsPolytope (D j)) (refD : ∀ j, faceRefines A.body (D j))
    (Dpen : ∀ j, ∃ (t : ℝ) (J : Body (m+3)), 0 < t ∧ D j = J+t • A.body)
    (lower : ∀ (S T : Body (m+2)) (F : Fin m → Body (m+2)), IsPolytope S → IsPolytope T →
      (∀ i, IsPolytope (F i)) → afVolume S S F * afVolume T T F ≤ afVolume S T F^2)
    (P Q : Body (m+3)) (pP : IsPolytope P) (pQ : IsPolytope Q)
    (rP : faceRefines A.body P) (rQ : faceRefines A.body Q) :
    afVolume P P (Fin.cons H D) * afVolume Q Q (Fin.cons H D) ≤ afVolume P Q (Fin.cons H D)^2 := by
  classical
  let G := A.body
  let u := A.normal
  let b := fun i => h G (u i).val
  let V := {L : Body (m+3) // IsPolytope L ∧ faceRefines G L}
  let s := fun L : V => fun i => h L.val (u i).val
  have polyH : IsPolytope H := hpencil ▸ polyB.add (A.poly.smul r)
  have refH : faceRefines G H := hpencil ▸ refB.add ((faceRefines.refl G).smul hr.le)
  let hH : V := ⟨H,polyH,refH⟩
  let p : V := ⟨P,pP,rP⟩
  let q : V := ⟨Q,pQ,rQ⟩
  have pres : (G : Set _) = supportRegion (fun i => (u i).val) b := A.present
  obtain ⟨X,a,ha,polyX,refs,coord⟩ := exists_support_basis G (fun i => (u i).val) b
    A.height_pos pres A.poly A.simple
  let M := supportMatrix G H D u X a
  have row (L : V) (i : ι) : (M *ᵥ s L) i = facetRow H D (u i) L.val :=
    supportMatrix_mulVec G H D u b pres (fun x hx => (A.simple x hx).1) X a
      (fun j => (ha j).le) (fun j => (refs j).1) coord L.val L.property.2 i
  have calc_pair (L T : V) : s L ⬝ᵥ (M *ᵥ s T) = afVolume L.val T.val (Fin.cons H D) := by
    change (∑ i, h L.val (u i).val * (M *ᵥ s T) i) = _
    simp_rw [row]
    exact mixed_pairing_from_rows G H D u b pres A.centered A.injective (fun x hx => (A.simple x hx).1)
      polyH polyD refH refD L.val T.val T.property.1 T.property.2
  have sym (L T : V) : s L ⬝ᵥ (M *ᵥ s T) = s T ⬝ᵥ (M *ᵥ s L) := by
    rw [calc_pair,calc_pair,afVolume_comm]
  choose S t pS rS ht coordS using A.signed_pencil H B polyB refB hr hpencil
  let sv := fun v : ι → ℝ => (⟨S v,pS v,rS v⟩ : V)
  have signed (v : ι → ℝ) : v = s (sv v) - t v • s hH := funext fun i => (coordS v i).symm
  have symmetric := isSymm_of_signed_support M s hH (fun v => ⟨sv v,t v,signed v⟩) sym
  have pencil (k : Fin (m+1)) : ∃ (t : ℝ) (J : Body (m+3)), 0 < t ∧ (Fin.cons H D : Fin (m+1) → Body (m+3)) k = J+t • G :=
    Fin.cases ⟨r,B,hr,hpencil⟩ Dpen k
  have summand (k) (Y : Body (m+3)) (ref : faceRefines G Y) :=
    summand_of_positive_pencil G ((Fin.cons H D : Fin (m+1) → Body (m+3)) k) Y (fun i => (u i).val) b A.height_pos pres A.poly A.simple ref (pencil k)
  have weight (i j) (ne : i ≠ j) := supportMatrix_positive_on_contacts G H D u b pres A.simple
    (fun _ => rfl) X a ha (fun j => (refs j).1) (fun j i => coord j i rfl) summand i j ne
  have conn (i j : ι) : Relation.ReflTransGen (fun i j => 0 < M i j) i j := by
    induction connected_facet_contacts G (fun i => (u i).val) b A.height_pos A.centered pres (fun _ => rfl) i j with
    | refl => exact .refl
    | tail _ edge ih => exact ih.tail ((weight _ _ edge.1).2 edge.2)
  let F := fun i j => projectedFace (D j) (u i)
  have full (i : ι) : (interior (projectedFace H (u i) : Set (Space (m+2)))).Nonempty := by
    have fi := projectedFace_interior_of_simple G u b pres (fun x hx => (A.simple x hx).2) i rfl
    rw [hpencil,projectedFace_add,projectedFace_smul _ _ hr]
    obtain ⟨x,hx⟩ := (projectedFace B (u i)).nonempty
    obtain ⟨y,hy⟩ := fi
    apply Exists.intro (x+r • y)
    apply mem_interior_body_add _ _ hx
    rw [ConvexBody.coe_smul,interior_smul₀ hr.ne']
    exact smul_mem_smul_set hy
  have expd (P Q : V) : s P ⬝ᵥ (M *ᵥ s Q) =
      ∑ i, s hH i * (afVolume (projectedFace P.val (u i)) (projectedFace Q.val (u i)) (F i) / (m+3 : ℝ)) := by
    rw [calc_pair,swap_first_third]
    exact (mixed_pairing_from_rows G P.val D u b pres A.centered A.injective
      (fun x hx => (A.simple x hx).1) P.property.1 polyD P.property.2 refD H Q.val Q.property.1 Q.property.2).symm.trans
      (Finset.sum_congr rfl fun i _ => by
        change h H (u i).val * (afVolume _ _ _ / _) = _
        rw [afVolume_comm])
  have hi := alexandrov_fenchel_of_projected_facets u H D polyH polyD lower (s hH) (fun _ => rfl) centerH
    M symmetric (fun i j n => (weight i j n).1) conn S pS t F (fun _ _ => rfl)
    (fun i => facetRow_self_positive G H D (u i) (full i) refH summand) (row hH)
    (fun v i => by
      conv_lhs => rw [signed v,Matrix.mulVec_sub,Matrix.mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,row,row]
      dsimp only [facetRow,sv,hH,F]
      ring)
    (fun v => by
      have e := quadratic_of_signed_chart M s hH
        (fun i L T => afVolume (projectedFace L.val (u i)) (projectedFace T.val (u i)) (F i) / (m+3:ℝ)) (s hH)
        sym expd v (sv v) (t v) (signed v)
      apply e.trans
      exact Finset.sum_congr rfl (fun i _ => by dsimp only [sv,hH]; ring))
    (s p) (s q) (by rw [calc_pair]; exact afVolume_nonneg_of_measure (mixedAreaMeasure_represents _) _)
  simpa only [calc_pair] using hi

end AFEquality.FacetMatrix
