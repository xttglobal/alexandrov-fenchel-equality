/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SingleFacetCut
import Mathlib.Order.Minimal

noncomputable section
namespace AFEquality.FacetMatrix
open Set Filter
open scoped RealInnerProductSpace Topology Pointwise
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem projected_full_of_strict (K : Body (n+1)) (N : ι → Sphere (n+1))
    (pr : (K : Set _) = supportRegion (fun i => (N i).val) (fun i => h K (N i).val))
    (i : ι) (x : Space (n+1)) (xn : ⟪(N i).val,x⟫ = h K (N i).val)
    (strict : ∀ j, j ≠ i → ⟪(N j).val,x⟫ < h K (N j).val) :
    (interior (projectedFace K (N i) : Set (Space n))).Nonempty := by
  classical
  let u := N i
  let L := (rotateNormal u).symm.toLinearMap.comp (Extrusion.insertZero (0 : Fin (n+1)))
  have normal (w : Space n) : ⟪u.val,L w⟫ = 0 := by
    rw [← normalCoordinates_fst]
    change (rotateNormal u ((rotateNormal u).symm (Extrusion.insertZero 0 w))) 0 = 0
    simp [Extrusion.insertZero]
  have tangent (w : Space n) : tangentCoordinates u (L w) = w := by
    change Extrusion.dropCoordinate 0 (rotateNormal u ((rotateNormal u).symm (Extrusion.insertZero 0 w))) = w
    rw [LinearIsometryEquiv.apply_symm_apply,Extrusion.drop_insertZero]
  let z := tangentCoordinates u x
  let Y := fun w : Space n => x+L (w-z)
  have cy : Continuous Y := continuous_const.add (L.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
  have hY (w : Space n) : ⟪u.val,Y w⟫ = h K u.val := by dsimp only [Y]; rw [inner_add_right,normal,add_zero,xn]
  have yz : Y z = x := by simp [Y]
  have ev (j) : ∀ᶠ w in 𝓝 z, ⟪(N j).val,Y w⟫ ≤ h K (N j).val := by
    by_cases eq : j=i
    · subst j; exact Eventually.of_forall (fun w => (hY w).le)
    · have open' : IsOpen {w : Space n | ⟪(N j).val,Y w⟫ < h K (N j).val} :=
        isOpen_lt (show Continuous (fun w => ⟪(N j).val,Y w⟫) from continuous_const.inner cy) continuous_const
      have event : ∀ᶠ w in 𝓝 z, ⟪(N j).val,Y w⟫ < h K (N j).val :=
        open'.mem_nhds (show ⟪(N j).val,Y z⟫ < h K (N j).val from yz ▸ strict j eq)
      exact event.mono (fun _ h => le_of_lt h)
  refine ⟨z,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [eventually_all.2 ev] with w hw
  rw [coe_projectedFace_eq_image_tangentCoordinates]
  have mem : Y w ∈ (K : Set _) := pr ▸ hw
  refine ⟨Y w,⟨mem,hY w⟩,?_⟩
  change tangentCoordinates u (x+L (w-z)) = w
  rw [map_add,tangent]
  change z+(w-z)=w
  abel

/-- Redundant rows can be removed from any centered finite unit-normal
presentation until each remaining row exposes a positive-area facet. -/
theorem exists_genuine_presentation (K : Body (n+1)) (pK : IsPolytope K)
    (cK : (0 : Space (n+1)) ∈ interior (K : Set _)) :
    ∃ (J : Type) (ft : Fintype J) (N : J → Sphere (n+1)),
      (K : Set _) = supportRegion (fun j => (N j).val) (fun j => h K (N j).val) ∧
        ∀ j, (interior (projectedFace K (N j) : Set (Space n))).Nonempty := by
  classical
  let I := polytopeFaces K pK
  choose u hu using fun F : I => exists_unitNormal_of_mem_polytopeFaces F.property
  have pr := polytope_eq_iInter_face_halfspaces pK cK u hu
  let presents := fun S : Finset I => ∀ x : Space (n+1), (∀ i ∈ S, ⟪(u i).val,x⟫ ≤ h K (u i).val) → x ∈ K
  have whole : presents Finset.univ := by
    intro x hx
    change x ∈ (K : Set _)
    rw [pr]
    exact mem_iInter.mpr fun j => hx j (Finset.mem_univ _)
  obtain ⟨S,hS⟩ := exists_minimalFor_of_wellFoundedLT presents Finset.card ⟨Finset.univ,whole⟩
  let N := fun j : S => u j.val
  have good : (K : Set _) = supportRegion (fun j => (N j).val) (fun j => h K (N j).val) :=
    Subset.antisymm (fun x hx j => le_support K (innerSL ℝ (N j).val) hx)
      (fun x hx => hS.1 x (fun j hj => hx ⟨j,hj⟩))
  refine ⟨S,inferInstance,N,good,fun j => ?_⟩
  have bad : ¬ presents (S.erase j.val) := by
    intro e
    have eq := hS.2 e (Finset.card_le_card (Finset.erase_subset _ _))
    exact (Nat.not_le_of_lt (Finset.card_erase_lt_of_mem j.property)) eq
  change ¬ ∀ x : Space (n+1), (∀ i ∈ S.erase j.val, ⟪(u i).val,x⟫ ≤ h K (u i).val) → x ∈ K at bad
  push Not at bad
  obtain ⟨w,hw,out⟩ := bad
  have high : h K (N j).val < ⟪(N j).val,w⟫ := by
    by_contra! no
    apply out
    apply hS.1 w
    intro i hi
    by_cases eq : i=j.val
    · exact eq ▸ no
    · exact hw i (Finset.mem_erase.mpr ⟨eq,hi⟩)
  have hp (i : S) : 0 < h K (N i).val := support_pos_of_zero_mem_interior cK
    (fun e => by simpa [e] using mem_sphere_zero_iff_norm.mp (N i).property)
  let a := h K (N j).val / ⟪(N j).val,w⟫
  have wpos := (hp j).trans high
  have ap : 0 < a := div_pos (hp j) wpos
  have al : a < 1 := (div_lt_one wpos).mpr high
  apply projected_full_of_strict K N good j (a • w)
  · exact (real_inner_smul_right ..).trans (div_mul_cancel₀ _ wpos.ne')
  · intro i ne
    rw [real_inner_smul_right]
    have comp := hw i.val (Finset.mem_erase.mpr ⟨(fun e => ne (Subtype.ext e)),i.property⟩)
    exact (mul_le_mul_of_nonneg_left comp ap.le).trans_lt (by simpa using mul_lt_mul_of_pos_right al (hp i))

/-- Every centered full-dimensional polytope admits a simple refining chart
whose every listed normal still exposes a facet of the given body. -/
theorem exists_simple_genuine_refinement (K : Body (n+1)) (pK : IsPolytope K)
    (cK : (0 : Space (n+1)) ∈ interior (K : Set _)) :
    ∃ (ι : Type) (ft : Fintype ι) (de : DecidableEq ι) (A : @SimpleFacetChart (n+1) ι ft de),
      faceRefines A.body K ∧ ∀ j, (interior (projectedFace K (A.normal j) : Set (Space n))).Nonempty := by
  classical
  obtain ⟨I,ft,u,pr,genuine⟩ := exists_genuine_presentation K pK cK
  let h₀ := fun i => h K (u i).val
  have basepos (i) : 0 < h₀ i := support_pos_of_zero_mem_interior cK
    (fun e => by simpa [e] using mem_sphere_zero_iff_norm.mp (u i).property)
  obtain ⟨b,R,_,eq,pR,cR,simple,ref⟩ := exists_simple_refinement_of_supportRegion K
    (fun i => (u i).val) h₀ basepos pr (U:=Set.univ) Filter.univ_mem
  let J := {j // h R (u j).val = b j}
  let normals := fun j : J => u j
  have positive (j) : 0 < b j := lt_of_lt_of_le (support_pos_of_zero_mem_interior cR
    (fun e => by simpa [e] using mem_sphere_zero_iff_norm.mp (u j).property))
    ((support_le R _).mpr fun x hx => (eq ▸ hx : x ∈ supportRegion (fun i => (u i).val) b) j)
  have present := supportRegion_tight R _ b positive eq
  obtain ⟨inj,sur⟩ := tight_presentation_simple R _ b eq simple
  have bh : (fun j : J => b j.val) = fun j => h R (normals j).val := funext fun j => j.property.symm
  rw [bh] at present sur
  let A : SimpleFacetChart (n+1) J :=
    ⟨R,pR,cR,normals,fun _ _ e => inj (congrArg Subtype.val e),present,sur⟩
  exact ⟨J,inferInstance,inferInstance,A,ref,fun j => genuine j.val⟩

end AFEquality.FacetMatrix
