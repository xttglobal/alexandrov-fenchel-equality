/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WulffContact
import AFEquality.CenteredTests

/-! Positive Wulff perturbations of an interior-centered body and their Hausdorff limit. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory Filter Metric
open scoped RealInnerProductSpace Topology Pointwise
variable {n m : ℕ}

theorem mem_of_sphere_bounds (K : Body n) (x : Space n)
    (bound : ∀ u : Sphere n, ⟪u.val,x⟫ ≤ h K u.val) : x ∈ K := by
  apply (mem_iff_le_support K x).mpr
  intro f
  let v := (InnerProductSpace.toDual ℝ (Space n)).symm f
  have eq : innerSL ℝ v = f := ContinuousLinearMap.ext fun y =>
    InnerProductSpace.toDual_symm_apply (x := y) (y := f)
  rw [← eq]
  change ⟪v,x⟫ ≤ h K v
  by_cases hv : v = 0
  · obtain ⟨y,hy⟩ := K.nonempty
    have b := le_support K (innerSL ℝ v) hy
    simpa [h,hv] using b
  let u := SubspaceProduct.unitDirection v hv
  have e : ‖v‖ • u.val = v := NormedSpace.norm_smul_normalize v
  have b := mul_le_mul_of_nonneg_left (bound u) (norm_nonneg v)
  rwa [← real_inner_smul_left,← h_smul_normal K _ (norm_nonneg v),e] at b

private theorem sphere_support_positive_lower (K : Body n)
    (center : (0 : Space n) ∈ interior (K : Set (Space n))) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : Sphere n, r ≤ h K u.val := by
  obtain ⟨r,hr,ball⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp center)
  refine ⟨r,hr,fun u => ?_⟩
  have unit := mem_sphere_zero_iff_norm.mp u.property
  have mem : r • u.val ∈ K := ball (mem_closedBall_zero_iff.mpr (by simp [norm_smul,abs_of_pos hr,unit]))
  have b : ⟪u.val,r • u.val⟫ ≤ h K u.val := le_support K (innerSL ℝ u.val) mem
  simpa [real_inner_smul_right,inner_self_eq_one_of_norm_eq_one unit] using b

/-- For each continuous change of height there are positive parameters and bodies tending
to the original body. The perturbed heights are upper bounds everywhere and exact almost
everywhere for the area measure of their own Wulff bodies. -/
theorem exists_wulff_variations (K : Body (m+2))
    (center : (0 : Space (m+2)) ∈ interior (K : Set _)) (f : C(Sphere (m+2),ℝ)) :
    ∃ (t : ℕ → ℝ) (W : ℕ → Body (m+2)), Tendsto W atTop (𝓝 K) ∧ ∀ j,
      0 < t j ∧ (0 : Space (m+2)) ∈ interior (W j : Set _) ∧
      (∀ u, sphereSupport (W j) u ≤ sphereSupport K u + t j * f u) ∧
      ∀ᵐ u ∂(mixedAreaMeasure (fun _ : Fin (m+1) => W j) : Measure _),
        sphereSupport (W j) u = sphereSupport K u + t j * f u := by
  obtain ⟨r,hr,rad⟩ := sphere_support_positive_lower K center
  obtain ⟨R,hR,Rbound⟩ := K.isBounded.exists_pos_norm_le
  let e := fun j : ℕ => (1 / ((j:ℝ)+1))/2
  have ep (j) : 0 < e j := by dsimp [e]; positivity
  have es (j) : e j < 1 := by
    have h : 1 / ((j:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simp)
    dsimp [e]; linarith
  have ec : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).div_const 2
  let a := r/(‖f‖+1)
  have ap : 0 < a := div_pos hr (by positivity)
  have aR : a * ‖f‖ ≤ r := by
    have eq : a * (‖f‖+1) = r := div_mul_cancel₀ _ (by positivity)
    nlinarith only [eq,ap]
  let t := fun j => e j * a
  have tp (j) : 0 < t j := mul_pos (ep j) ap
  let g := fun j => sphereSupport K + t j • f
  have sandwich (j) (u) :
      (1-e j)*h K u.val ≤ g j u ∧ g j u ≤ (1+e j)*h K u.val := by
    have up := f.norm_coe_le_norm u
    have ab : |t j * f u| ≤ e j * h K u.val := by
      rw [abs_mul,abs_of_pos (tp j)]
      calc
        t j * |f u| ≤ t j * ‖f‖ := mul_le_mul_of_nonneg_left up (tp j).le
        _ = e j * (a * ‖f‖) := mul_assoc ..
        _ ≤ e j * h K u.val := mul_le_mul_of_nonneg_left (aR.trans (rad u)) (ep j).le
    change (1-e j) * h K u.val ≤ h K u.val+t j*f u ∧ h K u.val+t j*f u ≤ (1+e j)*h K u.val
    obtain ⟨lo,hi⟩ := abs_le.mp ab
    constructor <;> linarith
  have gp (j u) : 0 < g j u := (mul_pos (sub_pos.mpr (es j)) (hr.trans_le (rad u))).trans_le (sandwich j u).1
  let W := fun j => wulffBody (g j) (fun u => (gp j u).le)
  have lower (j) : (1-e j) • K ≤ W j := by
    intro x hx u
    have bound : ⟪u.val,x⟫ ≤ h ((1-e j) • K) u.val := le_support _ (innerSL ℝ u.val) hx
    rw [h_smul (sub_nonneg.mpr (es j).le)] at bound
    exact bound.trans (sandwich j u).1
  have upper (j) : W j ≤ (1+e j) • K := by
    intro x hx
    apply mem_of_sphere_bounds
    intro u
    rw [h_smul (by linarith [ep j] : 0 ≤ 1+e j)]
    exact (hx u).trans (sandwich j u).2
  have cv : Tendsto W atTop (𝓝 K) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun _ => dist_nonneg) (g:=fun j => e j * R)
    · intro j
      apply hausdorffDist_le_of_mem_dist (mul_nonneg (ep j).le hR.le)
      · intro x hx
        obtain ⟨y,hy,rfl⟩ := upper j hx
        refine ⟨y,hy,?_⟩
        change dist ((1+e j) • y) y ≤ e j * R
        rw [dist_eq_norm,add_smul,one_smul,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (ep j).le]
        exact mul_le_mul_of_nonneg_left (Rbound y hy) (ep j).le
      · intro y hy
        refine ⟨(1-e j) • y,lower j (smul_mem_smul_set hy),?_⟩
        rw [dist_eq_norm,sub_smul,one_smul,sub_sub_cancel,norm_smul,Real.norm_of_nonneg (ep j).le]
        exact mul_le_mul_of_nonneg_left (Rbound y hy) (ep j).le
    · simpa using ec.mul_const R
  refine ⟨t,W,cv,fun j => ⟨tp j,interior_mono (lower j) (smul_body_centered K center (sub_pos.mpr (es j))),?_,?_⟩⟩
  · exact wulff_support_le (g j) _ 
  · exact wulff_contact_ae (g j) (gp j)

end AFEquality
