/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GenuineFacetRefinement
import AFEquality.WulffVariation

/-! Common simple normal frames in an arbitrarily thin spherical shell. -/

noncomputable section
namespace AFEquality.FacetMatrix
open Set Metric Filter
open scoped BigOperators RealInnerProductSpace Topology Pointwise

private theorem shell_polytope {n : ℕ} {ι : Type*} [Fintype ι]
    (K : ι → Body n) (poly : ∀ i, IsPolytope (K i)) {t : ℝ} (ht : 0 < t) :
    ∃ T : Body n, IsPolytope T ∧ (∀ i, faceRefines T (K i)) ∧
      ∀ u : Sphere n, 1 < h T u.val ∧ h T u.val < 1 + 3*t/4 := by
  classical
  let S := ∑ i, K i
  have polyS : IsPolytope S := by
    change IsPolytope (∑ i ∈ Finset.univ, K i)
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact isPolytope_pointBody (0 : Space n)
    | insert i F hi ih => rw [Finset.sum_insert hi]; exact (poly i).add ih
  let r := 1 + t/2
  have rp : 0 < r := by dsimp [r]; positivity
  let B := r • ballBody n
  obtain ⟨P,near,polyP⟩ := (Metric.dense_iff.mp (dense_polytopes n)) B (t/8) (by positivity)
  have distP : dist P B < t/8 := near
  have pb (u : Sphere n) : |h P u.val-r| < t/8 := by
    have d := ContinuousMap.dist_apply_le_dist (f := sphereSupport P) (g := sphereSupport B) u
    have L := (lipschitz_sphereSupport n).dist_le_mul P B
    rw [NNReal.coe_one, one_mul] at L
    have both := d.trans_lt (L.trans_lt distP)
    change |h P u.val - h (r • ballBody n) u.val| < t/8 at both
    rwa [h_smul rp.le,h_unitBall,mul_one] at both
  let M := ‖sphereSupport S‖ + 1
  have mp : 0 < M := by dsimp [M]; positivity
  let e := t / 8 / M
  have ep : 0 < e := by dsimp [e]; positivity
  have em : e*M = t/8 := div_mul_cancel₀ _ mp.ne'
  let T := P + e • S
  have refS : faceRefines T S := by
    have he := (faceRefines.right P (e • S)).smul (inv_pos.mpr ep).le
    simpa only [smul_smul,inv_mul_cancel₀ ep.ne',one_smul] using he
  refine ⟨T,polyP.add (polyS.smul e),
    fun i => refS.trans (faceRefines.summand Finset.univ K (Finset.mem_univ i)),?_⟩
  intro u
  have s : |h S u.val| < M := lt_of_le_of_lt ((sphereSupport S).norm_coe_le_norm u)
    (by dsimp [M]; linarith)
  have scale : |e * h S u.val| < t/8 := by
    rw [abs_mul,abs_of_pos ep,← em]
    exact mul_lt_mul_of_pos_left s ep
  have p := abs_lt.mp (pb u)
  have q := abs_lt.mp scale
  dsimp only [r] at p
  dsimp only [T]
  rw [h_add,h_smul ep.le]
  constructor <;> linarith

/-- The frame can refine every prescribed polytopal fan while all of its
support numbers, in every direction, lie between one and one plus `t`. -/
theorem exists_simple_frame_near_ball {n : ℕ} {ι : Type*} [Fintype ι]
    (K : ι → Body (n+1)) (poly : ∀ i, IsPolytope (K i)) {t : ℝ} (ht : 0 < t) :
    ∃ (J : Type) (ft : Fintype J) (de : DecidableEq J)
      (A : @SimpleFacetChart (n+1) J ft de),
      (∀ i, faceRefines A.body (K i)) ∧
      ∀ u : Sphere (n+1), 1 ≤ h A.body u.val ∧ h A.body u.val ≤ 1 + t := by
  classical
  obtain ⟨T,pT,refT,shell⟩ := shell_polytope K poly ht
  have inner_le (u : Sphere (n+1)) (x : Space (n+1)) :
      ⟪u.val,x⟫ ≤ ‖x‖ := by
    simpa [mem_sphere_zero_iff_norm.mp u.property] using real_inner_le_norm u.val x
  have center : (0 : Space (n+1)) ∈ interior (T : Set _) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [ball_mem_nhds (0 : Space (n+1)) zero_lt_one] with x hx
    apply mem_of_sphere_bounds T x
    intro u
    exact (inner_le u x).trans ((mem_ball_zero_iff.mp hx).trans (shell u).1).le
  obtain ⟨I,ft,u,pr,_⟩ := exists_genuine_presentation T pT center
  let a := 1 + 3*t/4
  have ap : 0 < a := by dsimp [a]; positivity
  let c := (1+t)/a
  have c1 : 1 < c := (one_lt_div ap).mpr (by dsimp [a]; linarith)
  have cp : 0 < c := zero_lt_one.trans c1
  let v := fun i => h T (u i).val
  have vp i : 0 < v i := zero_lt_one.trans (shell (u i)).1
  let U : Set (I → ℝ) := {b | ∀ i, 1 < b i ∧ b i < c*v i}
  have nb : U ∈ 𝓝 v := by
    apply eventually_all.2
    intro i
    have lo : ∀ᶠ b : I → ℝ in 𝓝 v, 1 < b i :=
      (isOpen_lt continuous_const (continuous_apply i)).mem_nhds (shell (u i)).1
    have hi : ∀ᶠ b : I → ℝ in 𝓝 v, b i < c*v i :=
      (isOpen_lt (continuous_apply i) continuous_const).mem_nhds
        (by change v i < c*v i; simpa only [one_mul] using mul_lt_mul_of_pos_right c1 (vp i))
    exact lo.and hi
  obtain ⟨b,R,near,eq,pR,cR,simple,ref⟩ := exists_simple_refinement_of_supportRegion T
    (fun i => (u i).val) v vp pr nb
  let J := {i // h R (u i).val = b i}
  let normals := fun i : J => u i
  have positive i : 0 < b i := zero_lt_one.trans (near i).1
  have present := supportRegion_tight R _ b positive eq
  obtain ⟨inj,sur⟩ := tight_presentation_simple R _ b eq simple
  have bh : (fun j : J => b j.val) = fun j => h R (normals j).val := funext fun j => j.property.symm
  rw [bh] at present sur
  let A : SimpleFacetChart (n+1) J :=
    ⟨R,pR,cR,normals,fun _ _ e => inj (congrArg Subtype.val e),present,sur⟩
  refine ⟨J,inferInstance,inferInstance,A,fun i => faceRefines.trans ref (refT i),?_⟩
  intro w
  have unit := mem_sphere_zero_iff_norm.mp w.property
  have win : w.val ∈ (R : Set _) := by
    rw [eq]
    intro i
    exact (inner_le (u i) w.val).trans (unit.le.trans (near i).1.le)
  change 1 ≤ h R w.val ∧ h R w.val ≤ 1+t
  refine ⟨?_,(support_le R _).mpr ?_⟩
  · have low : ⟪w.val,w.val⟫ ≤ h R w.val := le_support R (innerSL ℝ w.val) win
    simpa only [inner_self_eq_one_of_norm_eq_one unit] using low
  · intro x hx
    have small : c⁻¹ • x ∈ (T : Set _) := by
      rw [pr]
      intro i
      have hix := (eq ▸ hx : x ∈ supportRegion (fun i => (u i).val) b) i
      rw [real_inner_smul_right]
      have hc := mul_le_mul_of_nonneg_left (hix.trans (near i).2.le) (inv_pos.mpr cp).le
      simpa only [←mul_assoc,inv_mul_cancel₀ cp.ne',one_mul] using hc
    have bound : ⟪w.val,c⁻¹ • x⟫ ≤ h T w.val := le_support T (innerSL ℝ w.val) small
    rw [real_inner_smul_right] at bound
    have hc := mul_le_mul_of_nonneg_left (bound.trans (shell w).2.le) cp.le
    change c * (c⁻¹ * ⟪w.val,x⟫) ≤ c*a at hc
    change ⟪w.val,x⟫ ≤ 1+t
    simpa only [←mul_assoc,mul_inv_cancel₀ cp.ne',one_mul,c,div_mul_cancel₀ _ ap.ne'] using hc

end AFEquality.FacetMatrix
