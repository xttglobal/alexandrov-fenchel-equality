/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PlanarTriangleNormals
import AFEquality.CompositeFunctional
import AFEquality.CriticalSupportSpan
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Atomic mixed area difference of a triangle and its base edge. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set NormedSpace
open scoped RealInnerProductSpace
variable {d : ℕ}

private theorem unit_atom (u : Sphere d) : normalAtom u.val = Finsupp.single u 1 := by
  have nu := mem_sphere_zero_iff_norm.mp u.property
  have nz : u.val ≠ 0 := by rintro h; simp [h] at nu
  have e : unitDirection u.val nz = u := Subtype.ext (normalize_eq_self_of_norm_eq_one nu)
  simp [normalAtom,nz,e,nu]

private theorem atomic_ray_span {k : ℕ} (z : Sphere d →₀ ℝ) (r : Fin k → Space d)
    (cap : ∀ w, z w ≠ 0 → ∃ (i : Fin k) (t : ℝ), 0 ≤ t ∧ w.val = t • r i) :
    ∃ a : Fin k → ℝ, ∑ i, a i • normalAtom (r i) = z := by
  classical
  apply (Submodule.mem_span_range_iff_exists_fun ℝ).mp
  let U := Submodule.span ℝ (Set.range (fun i => normalAtom (r i)))
  change z ∈ U
  rw [← z.sum_single]
  apply Submodule.sum_mem
  intro w hw
  obtain ⟨i,t,ht,eq⟩ := cap w (Finsupp.mem_support_iff.mp hw)
  have mem : normalAtom (r i) ∈ U := Submodule.subset_span ⟨i,rfl⟩
  have one : Finsupp.single w (1:ℝ) ∈ U := by
    rw [← unit_atom w, eq,normalAtom_smul (r i) ht]
    exact U.smul_mem t mem
  simpa [Finsupp.smul_single] using U.smul_mem (z w) one

private def planarAtoms (K : Body 2) (hp : IsPolytope K) : Sphere 2 →₀ ℝ :=
  faceAtoms (fun _ : Fin 1 => K) (fun _ => hp)

private theorem planarAtoms_val (K : Body 2) (hp : IsPolytope K) (w : Sphere 2) :
    planarAtoms K hp w = bodyVolume (projectedFace K w) := by
  rw [planarAtoms,faceAtoms_apply]
  exact mixedVolume_self _

private theorem planarAtoms_test (K : Body 2) (hp : IsPolytope K) (P : Body 2) :
    atomTest P (planarAtoms K hp) = 2 * mixedVolume (Fin.cons P (fun _ : Fin 1 => K)) :=
  faceAtoms_test _ _ _

private theorem planarAtoms_centered (K : Body 2) (hp : IsPolytope K) (x : Space 2) :
    atomTest (pointBody x) (planarAtoms K hp) = 0 := by
  rw [planarAtoms_test,mixedVolume_point 0 x (by simp),mul_zero]

private theorem triangle_decomposition (a b u v : Space 2)
    (coord : ∀ x : Space 2, x = (-⟪x,a⟫) • u + (-⟪x,b⟫) • v) :
    ∃ cu cv cn : ℝ, planarAtoms (triangle a b) (triangle_poly ..) =
      cu • normalAtom u + cv • normalAtom v + cn • normalAtom (-(u+v)) := by
  let A := planarAtoms (triangle a b) (triangle_poly ..)
  let r : Fin 3 → Space 2 := ![u,v,-(u+v)]
  obtain ⟨c,hc⟩ := atomic_ray_span A r (by
    intro w hw
    obtain ⟨t,ht,e⟩ := triangle_normal_rays a b u v coord w (by simpa [A,planarAtoms_val] using hw)
    rcases e with e | e | e
    · exact ⟨0,t,ht.le,e⟩
    · exact ⟨1,t,ht.le,e⟩
    · exact ⟨2,t,ht.le,e⟩)
  refine ⟨c 0,c 1,c 2,?_⟩
  simpa [r,Fin.sum_univ_three,add_assoc] using hc.symm

private theorem edge_decomposition (a b u v : Space 2)
    (coord : ∀ x : Space 2, x = (-⟪x,a⟫) • u + (-⟪x,b⟫) • v) :
    ∃ cp cn : ℝ, planarAtoms (triangleEdge a b) (triangleEdge_poly ..) =
      cp • normalAtom (u+v) + cn • normalAtom (-(u+v)) := by
  let A := planarAtoms (triangleEdge a b) (triangleEdge_poly ..)
  let r : Fin 2 → Space 2 := ![u+v,-(u+v)]
  obtain ⟨c,hc⟩ := atomic_ray_span A r (by
    intro w hw
    obtain ⟨t,ht,e⟩ := triangleEdge_normal_rays a b u v coord w (by simpa [A,planarAtoms_val] using hw)
    rcases e with e | e
    · exact ⟨0,t,ht.le,e⟩
    · exact ⟨1,t,ht.le,e⟩)
  exact ⟨c 0,c 1,by simpa [r,Fin.sum_univ_two] using hc.symm⟩

private theorem normalAtom_off_halfspace (x p : Space d) (u : Sphere d)
    (hx : ⟪x,p⟫ ≤ 0) (hu : 0 < ⟪u.val,p⟫) : normalAtom x u = 0 := by
  classical
  by_cases nz : x = 0
  · simp [nz]
  have diff : unitDirection x nz ≠ u := by
    intro e
    have opp : ⟪(unitDirection x nz).val,p⟫ ≤ 0 := by
      change ⟪‖x‖⁻¹ • x,p⟫ ≤ 0
      rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hx
    exact hu.not_ge (e ▸ opp)
  simp [normalAtom,nz,diff]

private theorem atomTest_ball (x : Space d) : atomTest (ballBody d) (normalAtom x) = ‖x‖ := by
  classical
  by_cases nz : x = 0
  · simp [nz]
  simp [normalAtom,nz,atomTest,Finsupp.linearCombination_single,h_unitBall]

private theorem edge_ball_pos (a b : Space 2) (ne : a ≠ b) :
    0 < atomTest (ballBody 2) (planarAtoms (triangleEdge a b) (triangleEdge_poly ..)) := by
  let C : Fin 0 → Body 2 := Fin.elim0
  let E := triangleEdge a b
  have hc : CriticalCollection C := by rintro I ⟨i,_⟩; exact i.elim0
  have ha : a ∈ E := subset_convexHull ℝ ({a,b} : Set _) (by simp)
  have hb : b ∈ E := subset_convexHull ℝ ({a,b} : Set _) (by simp)
  have dir : a-b ∈ (affineSpan ℝ (E : Set (Space 2))).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (s:=(E : Set (Space 2))) ha hb
  have dim : 0 < Module.finrank ℝ (affineSpan ℝ (E : Set (Space 2))).direction :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨a-b,dir⟩,fun h => ne (sub_eq_zero.mp (congrArg Subtype.val h))⟩
  have pos := afVolume_nonpoint_ball_pos C hc E dim
  rw [afVolume_comm] at pos
  have ce : Fin.cons E C = fun _ : Fin 1 => E := funext fun i => by fin_cases i; rfl
  change 0 < mixedVolume (Fin.cons (ballBody 2) (Fin.cons E C)) at pos
  rw [ce] at pos
  rw [planarAtoms_test]
  exact mul_pos (by norm_num) pos

/-- For a pair of dual coordinates the difference of the two planar area
measures is a positive scalar multiple of the desired homogeneous-atom
defect. -/
theorem triangle_atom_defect (a b u v : Space 2)
    (ua : ⟪u,a⟫ = -1) (ub : ⟪u,b⟫ = 0) (va : ⟪v,a⟫ = 0) (vb : ⟪v,b⟫ = -1)
    (coord : ∀ x : Space 2, x = (-⟪x,a⟫) • u + (-⟪x,b⟫) • v) :
    ∃ t : ℝ, 0 < t ∧
      faceAtoms (fun _ : Fin 1 => triangle a b) (fun _ => triangle_poly ..) -
        faceAtoms (fun _ : Fin 1 => triangleEdge a b) (fun _ => triangleEdge_poly ..) =
      t • (normalAtom u + normalAtom v - normalAtom (u+v)) := by
  let T := planarAtoms (triangle a b) (triangle_poly ..)
  let E := planarAtoms (triangleEdge a b) (triangleEdge_poly ..)
  obtain ⟨cu,cv,cn,ht⟩ := triangle_decomposition a b u v coord
  obtain ⟨cp,ce,he⟩ := edge_decomposition a b u v coord
  have centra := planarAtoms_centered (triangle a b) (triangle_poly ..) a
  have centrb := planarAtoms_centered (triangle a b) (triangle_poly ..) b
  have centre := planarAtoms_centered (triangleEdge a b) (triangleEdge_poly ..) a
  rw [ht] at centra centrb
  rw [he] at centre
  simp only [map_add,map_smul,smul_eq_mul,atomTest_normalAtom,h_point,inner_add_left,inner_neg_left,
    ua,ub,va,vb] at centra centrb centre
  have e1 : cu = cn := by linarith
  have e2 : cv = cn := by linarith
  have e3 : cp = ce := by linarith
  rw [e1,e2] at ht
  rw [e3] at he
  let z := -(u+v)
  have az : ⟪z,a⟫ = 1 := by simp [z,inner_add_left,ua,va]
  have bz : ⟪z,b⟫ = 1 := by simp [z,inner_add_left,ub,vb]
  have nz : z ≠ 0 := by intro eq; simp [eq] at az
  let w := unitDirection z nz
  have wa : ⟪w.val,a⟫ = ‖z‖⁻¹ := by change ⟪‖z‖⁻¹ • z,a⟫ = _; rw [real_inner_smul_left,az,mul_one]
  have wb : ⟪w.val,b⟫ = ‖z‖⁻¹ := by change ⟪‖z‖⁻¹ • z,b⟫ = _; rw [real_inner_smul_left,bz,mul_one]
  have wp : 0 < ‖z‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr nz)
  have sw : 0 < ⟪w.val,a+b⟫ := by rw [inner_add_right,wa,wb]; linarith
  have u0 := normalAtom_off_halfspace u (a+b) w (by simp [inner_add_right,ua,ub]) sw
  have v0 := normalAtom_off_halfspace v (a+b) w (by simp [inner_add_right,va,vb]) sw
  have p0 := normalAtom_off_halfspace (u+v) (a+b) w (by norm_num [inner_add_left,inner_add_right,ua,ub,va,vb]) sw
  have nzval : normalAtom (-(u+v)) w = ‖z‖ := by
    change normalAtom z (unitDirection z nz) = _
    simp [normalAtom,nz]
  have shared : T w = E w := by
    change planarAtoms _ _ _ = planarAtoms _ _ _
    rw [planarAtoms_val,planarAtoms_val,triangle_shared_projectedFace a b w (wa.trans wb.symm) (wa ▸ wp)]
  change planarAtoms _ _ w = planarAtoms _ _ w at shared
  rw [ht,he] at shared
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,u0,v0,p0,nzval,mul_zero,zero_add] at shared
  have same : cn = ce := mul_right_cancel₀ (norm_ne_zero_iff.mpr nz) shared
  have ne : a ≠ b := by intro eq; rw [eq,ub] at ua; norm_num at ua
  have bp := edge_ball_pos a b ne
  rw [he] at bp
  simp only [map_add,map_smul,smul_eq_mul,atomTest_ball,norm_neg] at bp
  have positive : 0 < ce := by
    by_contra! neg
    have := mul_nonpos_of_nonpos_of_nonneg neg (norm_nonneg (u+v))
    linarith
  refine ⟨ce,positive,?_⟩
  change planarAtoms _ _ - planarAtoms _ _ = _
  rw [ht,he,same,smul_sub,smul_add]
  abel

/-- Every linearly independent pair of planar directions has a triangle and included
edge realizing its homogeneous-atom defect with a strictly positive scale. -/
theorem planar_defect_comparison (u v : Space 2) (ind : LinearIndependent ℝ ![u,v]) :
    ∃ (T E : Body 2) (pT : IsPolytope T) (pE : IsPolytope E) (t : ℝ),
      (E : Set (Space 2)) ⊆ (T : Set (Space 2)) ∧ 0 < t ∧
      faceAtoms (fun _ : Fin 1 => T) (fun _ => pT) -
        faceAtoms (fun _ : Fin 1 => E) (fun _ => pE) =
        t • (normalAtom u + normalAtom v - normalAtom (u+v)) := by
  classical
  let B := basisOfLinearIndependentOfCardEqFinrank ind (by simp)
  have eqB : (B : Fin 2 → Space 2) = ![u,v] := coe_basisOfLinearIndependentOfCardEqFinrank .. 
  let z := fun i : Fin 2 => (InnerProductSpace.toDual ℝ (Space 2)).symm ((-B.coord i).toContinuousLinearMap)
  have test (x : Space 2) (i : Fin 2) : ⟪x,z i⟫ = -B.repr x i := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply (x:=x)
  have e0 : B 0 = u := congrFun eqB 0
  have e1 : B 1 = v := congrFun eqB 1
  have val (i j : Fin 2) : ⟪B j,z i⟫ = -((Finsupp.single j (1 : ℝ)) i) := by rw [test,B.repr_self]
  have pair (x : Space 2) : x = (-⟪x,z 0⟫) • u + (-⟪x,z 1⟫) • v := by
    simpa only [test,neg_neg,Fin.sum_univ_two,e0,e1] using (B.sum_repr x).symm
  obtain ⟨t,ht,he⟩ := triangle_atom_defect (z 0) (z 1) u v
    (by rw [← e0,val]; simp) (by rw [← e0,val]; simp)
    (by rw [← e1,val]; simp) (by rw [← e1,val]; simp) pair
  exact ⟨_,_,triangle_poly ..,triangleEdge_poly ..,t,triangleEdge_subset ..,ht,he⟩

end AFEquality.SubspaceProduct
