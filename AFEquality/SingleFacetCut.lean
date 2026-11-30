/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PrescribedFacetNormals

noncomputable section
namespace AFEquality.FacetMatrix.SimpleFacetChart
open Set Filter
open scoped Topology Pointwise RealInnerProductSpace
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A shallow truncation by one prescribed halfspace refines the original
normal fan. Its presentation introduces only the chosen normal, and the
exposed face in that direction has nonempty tangential interior. -/
theorem single_facet_cut (A : SimpleFacetChart (n+1) ι) (u : Sphere (n+1)) :
    ∃ (T : Body (n+1)) (b : Option ι → ℝ),
      (T : Set _) = supportRegion (fun j => ((j.elim u A.normal)).val) b ∧
      IsPolytope T ∧ (0 : Space (n+1)) ∈ interior (T : Set _) ∧ faceRefines T A.body ∧
      (interior (projectedFace T u : Set (Space n))).Nonempty := by
  classical
  let K := A.body
  let N := fun j : Option ι => j.elim u A.normal
  let a := fun j : Option ι => h K (N j).val
  let b := fun t : ℝ => fun j : Option ι => j.elim (t*h K u.val) (A.heights K)
  have pos (v : Sphere (n+1)) : 0 < h K v.val := support_pos_of_zero_mem_interior A.centered
    (fun e => by simpa [e] using mem_sphere_zero_iff_norm.mp v.property)
  have pr : (K : Set _) = supportRegion (fun j => (N j).val) a := by
    apply Subset.antisymm (fun x hx j => le_support K (innerSL ℝ (N j).val) hx)
    intro x hx
    rw [A.present]
    exact fun i => hx (some i)
  have limit : Tendsto b (𝓝[<] 1) (𝓝 a) := by
    apply tendsto_pi_nhds.2
    rintro (_|j)
    · change Tendsto (fun r : ℝ => r*h K u.val) (𝓝[<] 1) (𝓝 (h K u.val))
      have c : Continuous (fun r : ℝ => r*h K u.val) := by fun_prop
      exact (c.tendsto' 1 (h K u.val) (one_mul _)).mono_left nhdsWithin_le_nhds
    · exact tendsto_const_nhds
  have fix := eventually_normal_cones_refine (fun j => (N j).val) a (fun j => pos _) (pr ▸ K.isCompact)
  have et : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t := nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0:ℝ)<1))
  have before : ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 := self_mem_nhdsWithin
  obtain ⟨t,ht,ht1,cones⟩ := (et.and (before.and (limit.eventually fix))).exists
  let D := supportRegion (fun j => (N j).val) (b t)
  have inc : D ⊆ (K : Set _) := by
    intro x hx
    rw [A.present]
    exact fun i => hx (some i)
  have positive (j : Option ι) : 0 < b t j := by
    cases j with
    | none => exact mul_pos ht (pos u)
    | some j => exact pos _
  have cD : (0 : Space (n+1)) ∈ interior D := by
    apply mem_interior_iff_mem_nhds.mpr
    apply eventually_all.2
    intro j
    have ev : ∀ᶠ x : Space (n+1) in 𝓝 0, ⟪(N j).val,x⟫ < b t j :=
      (isOpen_lt (show Continuous (fun x => ⟪(N j).val,x⟫) by fun_prop) continuous_const).mem_nhds
        (by simpa using positive j)
    exact ev.mono fun _ hx => hx.le
  let T : Body (n+1) := ⟨D,convex_supportRegion _ _,K.isCompact.of_isClosed_subset
    (supportRegion_isClosed _ _) inc,⟨0,interior_subset cD⟩⟩
  have pT : IsPolytope T := isPolytope_of_supportRegion T _ (b t) rfl
  have ref : faceRefines T K := face_equality_of_vertex_cones T K pT (fun x hx => by
    change ∃ y ∈ (K : Set _), ∀ v, (∀ z ∈ D, ⟪v,z⟫ ≤ ⟪v,x⟫) → ∀ z ∈ (K : Set _), ⟪v,z⟫ ≤ ⟪v,y⟫
    rw [pr]
    exact cones x hx.1)
  obtain ⟨v,hv⟩ := exposedFace_nonempty K u.val
  let x := t • v
  have hi : x ∈ interior (K : Set _) := by
    have c := K.convex.combo_interior_self_subset_interior (a:=1-t) (b:=t) (by linarith : 0<1-t) ht.le (by ring)
    exact c ⟨(1-t) • (0:Space (n+1)),smul_mem_smul_set A.centered,x,smul_mem_smul_set hv.1,by simp⟩
  have xn : ⟪u.val,x⟫ = b t none := by change ⟪u.val,t • v⟫ = t*h K u.val; rw [real_inner_smul_right,hv.2]
  have toT (y : Space (n+1)) (hy : y ∈ K) (yh : ⟪u.val,y⟫ = b t none) : y ∈ T := by
    change ∀ j, ⟪(N j).val,y⟫ ≤ b t j
    rintro (_|j)
    · exact yh.le
    · exact le_support K (innerSL ℝ (A.normal j).val) hy
  have he : h T u.val = b t none := le_antisymm
    ((support_le T _).2 (fun y hy => hy none)) (xn ▸ le_support T (innerSL ℝ u.val) (toT x (interior_subset hi) xn))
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
  have yz : Y z = x := by simp [Y]
  refine ⟨T,b t,rfl,pT,cD,ref,z,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [(cy.tendsto' _ _ yz).eventually (mem_interior_iff_mem_nhds.mp hi)] with w hw
  rw [coe_projectedFace_eq_image_tangentCoordinates]
  have yn : ⟪u.val,Y w⟫ = b t none := by dsimp only [Y]; rw [inner_add_right,normal,add_zero,xn]
  refine ⟨Y w,⟨toT _ hw yn,yn.trans he.symm⟩,?_⟩
  dsimp only [Y]
  rw [map_add,tangent]
  change z+(w-z)=w
  abel

end AFEquality.FacetMatrix.SimpleFacetChart
