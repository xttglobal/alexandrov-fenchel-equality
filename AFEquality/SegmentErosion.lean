/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WulffVariation
import AFEquality.ChartFlats

/-! One-sided erosion by a segment. Compactness of the
unit sphere gives inward motion by testing the active supporting normals. -/

noncomputable section
namespace AFEquality
open Set Metric Filter
open scoped RealInnerProductSpace Topology

theorem interior_strict_support {n : ℕ} (K : Body n) {c : Space n} (hc : c ∈ interior (K : Set _))
    (u : Sphere n) : ⟪u.val,c⟫ < sphereSupport K u := by
  obtain ⟨r,hr,inc⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  have unit := mem_sphere_zero_iff_norm.mp u.property
  have point : c+r • u.val ∈ K := inc (by
    rw [mem_closedBall_iff_norm,add_sub_cancel_left,norm_smul,unit,mul_one,Real.norm_of_nonneg hr.le])
  have h : ⟪u.val,c+r • u.val⟫ ≤ sphereSupport K u := le_support K (innerSL ℝ u.val) point
  rw [inner_add_right,real_inner_smul_right,inner_self_eq_one_of_norm_eq_one unit,mul_one] at h
  linarith

/-- Adding any positive inward component makes a tangent vector feasible
for all sufficiently small positive times. -/
theorem eventually_inward_motion {n : ℕ} (K : Body n) {c x : Space n}
    (hc : c ∈ interior (K : Set _)) (hx : x ∈ K) (d : Space n)
    (tangent : ∀ u : Sphere n, ⟪u.val,x⟫ = sphereSupport K u → ⟪u.val,d⟫ ≤ 0)
    {θ : ℝ} (pos : 0 < θ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x+t • (d+θ • (c-x)) ∈ K := by
  let v := d+θ • (c-x)
  let g (u : Sphere n) := sphereSupport K u-⟪u.val,x⟫
  let f (u : Sphere n) := ⟪u.val,v⟫
  let T := {u : Sphere n | 0 ≤ f u}
  have cg : Continuous g := (sphereSupport K).continuous.sub (continuous_subtype_val.inner continuous_const)
  have cf : Continuous f := continuous_subtype_val.inner continuous_const
  have nn (u : Sphere n) : 0 ≤ g u := sub_nonneg.mpr (le_support K (innerSL ℝ u.val) hx)
  have gt (u : Sphere n) (hu : u ∈ T) : 0 < g u := by
    by_contra! low
    have eq := sub_eq_zero.mp ((nn u).antisymm' low)
    have neg := mul_neg_of_pos_of_neg pos (sub_neg.mpr ((interior_strict_support K hc u).trans_eq eq))
    have h := tangent u eq.symm
    change 0 ≤ ⟪u.val,d+θ • (c-x)⟫ at hu
    rw [inner_add_right,real_inner_smul_right,inner_sub_right] at hu
    linarith
  have lb : ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ T, ε ≤ g u := by
    by_cases ne : T.Nonempty
    · obtain ⟨u,hu,low⟩ := (isClosed_le continuous_const cf).isCompact.exists_isMinOn ne cg.continuousOn
      exact ⟨g u,gt u hu,fun _ h => low h⟩
    · exact ⟨1,zero_lt_one,fun u h => (ne ⟨u,h⟩).elim⟩
  obtain ⟨ε,he,low⟩ := lb
  have lim : Tendsto (fun t : ℝ => t*‖v‖) (𝓝[>] 0) (𝓝 0) := by
    have cts : Continuous (fun t : ℝ => t*‖v‖) := by fun_prop
    simpa only [zero_mul] using cts.continuousWithinAt.tendsto (x := (0:ℝ)) (s := Ioi 0)
  filter_upwards [lim.eventually_lt_const he,(self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)] with t ht tp
  apply mem_of_sphere_bounds
  intro u
  change ⟪u.val,x+t • v⟫ ≤ sphereSupport K u
  rw [inner_add_right,real_inner_smul_right]
  apply le_of_sub_nonneg
  change 0 ≤ sphereSupport K u-(⟪u.val,x⟫+t*f u)
  have h : t*f u ≤ g u := by
    by_cases hT : u ∈ T
    · have upper := real_inner_le_norm u.val v
      rw [mem_sphere_zero_iff_norm.mp u.property,one_mul] at upper
      exact (mul_le_mul_of_nonneg_left upper tp.le).trans (ht.le.trans (low u hT))
    · exact (mul_nonpos_of_nonneg_of_nonpos tp.le (le_of_not_ge hT)).trans (nn u)
  dsimp [g] at h
  linarith

def erosionSet {n : ℕ} (K : Body n) (v : Space n) : Set (Space n) :=
  {x ∈ K | x+v ∈ K}

def segmentErosion {n : ℕ} (K : Body n) (v : Space n) : Body n := by
  classical
  by_cases ne : (erosionSet K v).Nonempty
  · refine ⟨erosionSet K v,?_,K.isCompact.inter_right (K.isCompact.isClosed.preimage
      (continuous_id.add continuous_const)),ne⟩
    intro x hx y hy a b ha hb sum
    refine ⟨K.convex hx.1 hy.1 ha hb sum,?_⟩
    have mem := K.convex hx.2 hy.2 ha hb sum
    have eq : a • x+b • y+v = a • (x+v)+b • (y+v) := by
      calc
        _ = a • x+b • y+(a+b) • v := by rw [sum,one_smul]
        _ = _ := by module
    rw [eq]
    exact mem
  · exact K

theorem coe_segmentErosion {n : ℕ} (K : Body n) (v : Space n) (ne : (erosionSet K v).Nonempty) :
    (segmentErosion K v : Set (Space n)) = erosionSet K v := by simp [segmentErosion,ne]

theorem h_segmentErosion_upper {n : ℕ} (K : Body n) (v : Space n) (ne : (erosionSet K v).Nonempty)
    (u : Sphere n) : sphereSupport (segmentErosion K v) u ≤ sphereSupport K u-max 0 ⟪u.val,v⟫ := by
  apply (support_le _ (innerSL ℝ u.val)).mpr
  intro y hy
  change y ∈ (segmentErosion K v : Set _) at hy
  rw [coe_segmentErosion K v ne] at hy
  have a : ⟪u.val,y⟫ ≤ sphereSupport K u := le_support K (innerSL ℝ u.val) hy.1
  have b : ⟪u.val,y+v⟫ ≤ sphereSupport K u := le_support K (innerSL ℝ u.val) hy.2
  rw [inner_add_right] at b
  change ⟪u.val,y⟫ ≤ _
  rcases le_total (0:ℝ) ⟪u.val,v⟫ with lo | hi
  · rw [max_eq_right lo]; linarith
  · rw [max_eq_left hi,sub_zero]; exact a

/-- Uniform bounds on the support quotient, including when the exposed
face has positive dimension. -/
theorem segmentErosion_quotient_bounds {n : ℕ} (K : Body n) (c : Space n) {ρ : ℝ} (hρ : 0 < ρ)
    (innerBall : closedBall c ρ ⊆ (K : Set (Space n))) (w u : Sphere n) {t : ℝ} (ht : 0 < t)
    (small : t ≤ ρ) :
    -(‖sphereSupport K‖+‖c‖)/ρ ≤
        (sphereSupport (segmentErosion K (t • w.val)) u-sphereSupport K u)/t ∧
      (sphereSupport (segmentErosion K (t • w.val)) u-sphereSupport K u)/t ≤ -max 0 ⟪u.val,w.val⟫ := by
  obtain ⟨x,hx,active⟩ := exposedFace_nonempty K u.val
  let s := t/ρ
  have hs : 0 < s := div_pos ht hρ
  have hs' : s ≤ 1 := (div_le_one hρ).mpr small
  have product : s*ρ=t := div_mul_cancel₀ _ hρ.ne'
  have center := innerBall (mem_closedBall_self hρ.le)
  have shifted : c+ρ • w.val ∈ K := innerBall (by
    rw [mem_closedBall_iff_norm,add_sub_cancel_left,norm_smul,mem_sphere_zero_iff_norm.mp w.property,
      mul_one,Real.norm_of_nonneg hρ.le])
  let y := (1-s) • x+s • c
  have mem : y ∈ erosionSet K (t • w.val) := by
    refine ⟨K.convex hx center (sub_nonneg.mpr hs') hs.le (sub_add_cancel ..),?_⟩
    have incl := K.convex hx shifted (sub_nonneg.mpr hs') hs.le (sub_add_cancel 1 s)
    change y+t • w.val ∈ (K : Set _)
    simpa only [y,smul_add,← mul_smul,product,add_assoc] using incl
  have yn : y ∈ (segmentErosion K (t • w.val) : Set _) := by rwa [coe_segmentErosion K _ ⟨y,mem⟩]
  have low : ⟪u.val,y⟫ ≤ sphereSupport (segmentErosion K (t • w.val)) u := le_support _ (innerSL ℝ u.val) yn
  change (⟪u.val,(1-s) • x+s • c⟫ : ℝ) ≤ _ at low
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,active] at low
  have hk : sphereSupport K u ≤ ‖sphereSupport K‖ := (le_abs_self _).trans ((sphereSupport K).norm_coe_le_norm u)
  have bound := real_inner_le_norm u.val (-c)
  rw [inner_neg_right,mem_sphere_zero_iff_norm.mp u.property,one_mul,norm_neg] at bound
  have upper := h_segmentErosion_upper K _ ⟨y,mem⟩ u
  rw [real_inner_smul_right] at upper
  have ma : max 0 (t*⟪u.val,w.val⟫) = t*max 0 ⟪u.val,w.val⟫ := by rw [mul_max_of_nonneg _ _ ht.le,mul_zero]
  rw [ma] at upper
  refine ⟨(le_div_iff₀ ht).mpr ?_,(div_le_iff₀ ht).mpr (by linarith)⟩
  have scale : -(‖sphereSupport K‖+‖c‖)/ρ*t = -s*(‖sphereSupport K‖+‖c‖) := by dsimp [s]; ring
  rw [scale]
  change (1-s)*sphereSupport K u+s*⟪u.val,c⟫ ≤ _ at low
  nlinarith only [low,mul_le_mul_of_nonneg_left hk hs.le,mul_le_mul_of_nonneg_left bound hs.le]

/-- At a support point where every active normal lies in the same closed
half-space, the one-sided derivative of the eroded support function is
the negative support function of the segment. -/
theorem segmentErosion_support_derivative {n : ℕ} (K : Body n) {c : Space n}
    (hc : c ∈ interior (K : Set _)) (w u : Sphere n) (x : Space n)
    (hx : x ∈ exposedFace K u.val)
    (sides : (∀ v : Sphere n, ⟪v.val,x⟫ = sphereSupport K v → 0 ≤ ⟪v.val,w.val⟫) ∨
      (∀ v : Sphere n, ⟪v.val,x⟫ = sphereSupport K v → ⟪v.val,w.val⟫ ≤ 0)) :
    Tendsto (fun t : ℝ => (sphereSupport (segmentErosion K (t • w.val)) u-sphereSupport K u)/t)
      (𝓝[>] 0) (𝓝 (-max 0 ⟪u.val,w.val⟫)) := by
  let T (d : Space n) := ∀ v : Sphere n, ⟪v.val,x⟫ = sphereSupport K v → ⟪v.val,d⟫ ≤ 0
  obtain ⟨d,hd,hw,eq⟩ : ∃ d : Space n, T d ∧ T (d+w.val) ∧ ⟪u.val,d⟫ = -max 0 ⟪u.val,w.val⟫ := by
    rcases sides with plus | minus
    · exact ⟨-w.val,(fun v h => by rw [inner_neg_right]; exact neg_nonpos.mpr (plus v h)),
        (fun _ _ => by simp),by rw [inner_neg_right,max_eq_right (plus u hx.2)]⟩
    · exact ⟨0,(fun _ _ => by simp),(fun v h => by simpa using minus v h),by simp [max_eq_left (minus u hx.2)]⟩
  obtain ⟨ρ,hρ,ball⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have approx : Tendsto (fun θ : ℝ => ⟪u.val,d⟫+θ*⟪u.val,c-x⟫) (𝓝[>] 0) (𝓝 ⟪u.val,d⟫) := by
      have cts : Continuous (fun θ : ℝ => ⟪u.val,d⟫+θ*⟪u.val,c-x⟫) := by fun_prop
      simpa only [zero_mul,add_zero] using cts.continuousWithinAt.tendsto (x := (0:ℝ)) (s := Ioi 0)
    have near := approx.eventually_const_lt (hb.trans_eq eq.symm)
    obtain ⟨θ,hbθ,pos⟩ := (near.and (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
    filter_upwards [eventually_inward_motion K hc hx.1 d hd pos,
      eventually_inward_motion K hc hx.1 (d+w.val) hw pos,
      (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)] with t first second tp
    let y := x+t • (d+θ • (c-x))
    have mem : y ∈ erosionSet K (t • w.val) := by
      refine ⟨first,?_⟩
      convert second using 1
      dsimp [y]; module
    have yn : y ∈ (segmentErosion K (t • w.val) : Set _) := by rwa [coe_segmentErosion K _ ⟨y,mem⟩]
    have lower : ⟪u.val,y⟫ ≤ sphereSupport (segmentErosion K (t • w.val)) u := le_support _ (innerSL ℝ u.val) yn
    change ⟪u.val,x+t • (d+θ • (c-x))⟫ ≤ _ at lower
    rw [inner_add_right,real_inner_smul_right,inner_add_right,real_inner_smul_right,hx.2] at lower
    apply (lt_div_iff₀ tp).mpr
    change b < ⟪u.val,d⟫+θ*⟪u.val,c-x⟫ at hbθ
    change sphereSupport K u+t*(⟪u.val,d⟫+θ*⟪u.val,c-x⟫) ≤ _ at lower
    linarith only [mul_lt_mul_of_pos_left hbθ tp,lower]
  · intro b hb
    filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0),
      ((eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds)] with t pos small
    exact (segmentErosion_quotient_bounds K c hρ ball w u pos small.le).2.trans_lt hb

end AFEquality
