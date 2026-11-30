/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolytopalRigidity
import AFEquality.FacetConnectivity
import AFEquality.FacetVariation

noncomputable section
namespace AFEquality.FacetMatrix.SimpleFacetChart
open Set
open scoped RealInnerProductSpace Pointwise
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- A specified normal component and a specified tangent vector determine a
point in the ambient Euclidean space of an exposed facet. -/
theorem exists_normal_tangent_coordinates {n : ℕ} (u : Sphere (n+1)) (c : ℝ) (v : Space n) :
    ∃ y : Space (n+1), ⟪u.val,y⟫ = c ∧ tangentCoordinates u y = v := by
  let z : Space (n+1) := WithLp.toLp 2 (Fin.cons c (fun j => v j))
  refine ⟨(rotateNormal u).symm z,?_,?_⟩
  · rw [← normalCoordinates_fst]
    change (rotateNormal u ((rotateNormal u).symm z)) 0 = c
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  · change WithLp.toLp 2 (fun k => (rotateNormal u ((rotateNormal u).symm z)) (Fin.succAbove 0 k)) = v
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext k
    simp [z,Fin.zero_succAbove]

/-- In a simple chart, a translation on every projected facet forces the
original bodies to be translates. The translation vectors at neighboring
facets obey the same independent normal equations at a common vertex. -/
theorem translate_of_projected_translates (A : SimpleFacetChart (m+2) ι) (P Q : Body (m+2))
    (rP : faceRefines A.body P) (rQ : faceRefines A.body Q)
    (facet : ∀ i, ∃ w : Space (m+1),
      projectedFace P (A.normal i) = projectedFace Q (A.normal i) + pointBody w) :
    ∃ y : Space (m+2), P = Q + pointBody y := by
  let K := A.body
  let u := A.normal
  let f := fun i => h P (u i).val - h Q (u i).val
  choose t ht using facet
  choose y normal tangent using fun i => exists_normal_tangent_coordinates (u i) (f i) (t i)
  let meet := fun i j => (exposedFace K (u i).val ∩ exposedFace K (u j).val).Nonempty
  have bound (i j : ι) (hit : meet i j) : ⟪(u j).val,y i⟫ = f j := by
    have cp := contact_of_refines_simple K P (fun i => (u i).val) (A.heights K)
      A.present (fun x hx => (A.simple x hx).1) rP hit
    have cq := contact_of_refines_simple K Q (fun i => (u i).val) (A.heights K)
      A.present (fun x hx => (A.simple x hx).1) rQ hit
    have sp := projectedFace_support_at_meeting_normal P (u i) (u j).val cp
    have sq := projectedFace_support_at_meeting_normal Q (u i) (u j).val cq
    have he := tangentCoordinates_inner (u i) (u j).val (y i)
    rw [normal,tangent] at he
    have stem : projectedFace P (u i) = projectedFace Q (u i) + pointBody (t i) := ht i
    rw [stem,h_add,h_point,sq] at sp
    dsimp only [f] at he ⊢
    linarith only [sp,he,mul_sub ⟪(u i).val,(u j).val⟫ (h P (u i).val) (h Q (u i).val)]
  have neighbor (i j : ι) (hit : meet i j) : y i = y j := by
    have F := isExposed_exposedFace K ((u i).val+(u j).val)
    obtain ⟨x,hx⟩ := (F.isCompact K.isCompact).extremePoints_nonempty (exposedFace_nonempty K _)
    have add := hx.1.2
    rw [inner_add_left,(exposedFaces_meet_iff K _ _).mp hit] at add
    have vi : ⟪(u i).val,x⟫ ≤ h K (u i).val := le_support K (innerSL ℝ (u i).val) hx.1.1
    have vj : ⟪(u j).val,x⟫ ≤ h K (u j).val := le_support K (innerSL ℝ (u j).val) hx.1.1
    have fi : x ∈ exposedFace K (u i).val := ⟨hx.1.1,by linarith only [add,vi,vj]⟩
    have fj : x ∈ exposedFace K (u j).val := ⟨hx.1.1,by linarith only [add,vi,vj]⟩
    apply (A.simple x (F.isExtreme.extremePoints_subset_extremePoints hx)).1
    funext k
    have fk : x ∈ exposedFace K (u k).val := ⟨hx.1.1,(Finset.mem_filter.mp k.property).2⟩
    exact (bound i k ⟨x,fi,fk⟩).trans (bound j k ⟨x,fj,fk⟩).symm
  let i₀ := Classical.choice (inferInstance : Nonempty ι)
  have constant (i : ι) : y i₀ = y i := by
    induction connected_facet_contacts K (fun i => (u i).val) (A.heights K) A.height_pos
      A.centered A.present (fun _ => rfl) i₀ i with
    | refl => rfl
    | tail _ h ih => exact ih.trans (neighbor _ _ h.2)
  refine ⟨y i₀,eq_of_support_on_simple_fan K P _ (fun i => (u i).val) (A.heights K)
    A.present (fun z hz => (A.simple z hz).1) rP (rQ.add (faceRefines_pointBody K _)) ?_⟩
  intro i _
  rw [h_add,h_point,constant i,normal i]
  dsimp [f]
  ring

end AFEquality.FacetMatrix.SimpleFacetChart
