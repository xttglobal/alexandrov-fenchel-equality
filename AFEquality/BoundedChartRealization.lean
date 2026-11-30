/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.LocalChartRealization
import AFEquality.BlaschkeSelection

/-! Uniformly bounded realizations on compact windows. A common bound on a
thickening controls all supporting slopes and intercepts simultaneously. -/

noncomputable section
namespace AFEquality.Extrusion
open Set Metric
open scoped RealInnerProductSpace
variable {n : ℕ}

private def chartLift (i : Fin (n+1)) (z : Space n × (Space n →L[ℝ] ℝ) × ℝ) :=
  insertZero i ((InnerProductSpace.toDual ℝ (Space n)).symm z.2.1) +
    (z.2.1 z.1-z.2.2) • EuclideanSpace.single i (1:ℝ)

private theorem eval_chartLift (i : Fin (n+1)) (x z : Space n) (p : Space n →L[ℝ] ℝ) (v : ℝ) :
    ⟪chartVector i z,chartLift i (x,p,v)⟫ = v+p (z-x) := by
  let L := InnerProductSpace.toDual ℝ (Space n)
  have drop : dropCoordinate i (chartLift i (x,p,v)) = L.symm p := by
    ext j
    simp [chartLift,L,dropCoordinate,insertZero,Fin.succAbove_ne,PiLp.add_apply,PiLp.smul_apply]
  have last : chartLift i (x,p,v) i = p x-v := by
    simp [chartLift,insertZero,PiLp.add_apply,PiLp.smul_apply]
  rw [inner_chartVector,drop,last,real_inner_comm (L.symm p) z,InnerProductSpace.toDual_symm_apply,map_sub]
  ring

/-- Every convex potential bounded on the same thickening admits a support
chart representative inside one compact subset of the ambient body space. -/
theorem exists_compact_chart_representatives (i : Fin (n+1)) {Ω K : Set (Space n)}
    (ho : IsOpen Ω) (hk : IsCompact K) (hne : K.Nonempty) {δ M : ℝ} (hd : 0<δ) (hm : 0≤M)
    (inc : cthickening δ K ⊆ Ω) :
    ∃ S : Set (Body (n+1)), IsCompact S ∧ ∀ f : Space n → ℝ, ConvexOn ℝ Ω f →
      (∀ x ∈ cthickening δ K, |f x| ≤ M) → ∃ B ∈ S, EqOn (chartFunction i B) f K := by
  let P := 2*M/δ
  let Z := K ×ˢ (closedBall (0 : Space n →L[ℝ] ℝ) P ×ˢ Icc (-M) M)
  let A := convexHull ℝ (chartLift i '' Z)
  have cz : IsCompact Z := hk.prod ((isCompact_closedBall _ _).prod isCompact_Icc)
  have lift_cont : Continuous (chartLift i) := by
    apply ((insertZero i).continuous_of_finiteDimensional.comp
      ((InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp (continuous_fst.comp continuous_snd))).add
    exact ((((continuous_fst.comp continuous_snd).clm_apply continuous_fst).sub
      (continuous_snd.comp continuous_snd)).smul continuous_const)
  have ca : IsCompact A := compact_convexHull (cz.image lift_cont)
  refine ⟨_,isCompact_bodies_subset ca,?_⟩
  intro f cv bounded
  have kin : K ⊆ cthickening δ K := self_subset_cthickening K
  have control (x : Space n) (hx : x∈K) (p : Space n →L[ℝ] ℝ) (hp : p∈subgradOn Ω f x) : ‖p‖ ≤ P := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (show 0≤P by dsimp [P]; positivity)
    have edge (v : Space n) (hv : ‖v‖=1) : p v ≤ P := by
      have hy : x+δ • v ∈ cthickening δ K := closedBall_subset_cthickening hx δ (by
        rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hd,hv,mul_one])
      have h := hp _ (inc hy)
      simp only [add_sub_cancel_left,map_smul,smul_eq_mul] at h
      apply (le_div_iff₀ hd).mpr
      linarith [(abs_le.mp (bounded _ hy)).2,(abs_le.mp (bounded x (kin hx))).1,
        mul_comm δ (p v)]
    intro v hv
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨by simpa using neg_le_neg (edge (-v) (by simpa using hv)),edge v hv⟩
  let H (z : Space n) := {w : Space (n+1) | ⟪chartVector i z,w⟫ ≤ f z}
  let C := A ∩ ⋂ z ∈ Ω, H z
  have closedH (z) : IsClosed (H z) := isClosed_le (innerSL ℝ (chartVector i z)).continuous continuous_const
  have convH (z) : Convex ℝ (H z) :=
    convex_halfSpace_le (innerSL ℝ (chartVector i z)).toLinearMap.isLinear _
  have witness (x : Space n) (hx : x∈K) : ∃ w∈C, ⟪chartVector i x,w⟫ = f x := by
    obtain ⟨p,hp⟩ := subgradOn_nonempty ho cv (inc (kin hx))
    refine ⟨chartLift i (x,p,f x),⟨subset_convexHull ℝ _ ⟨(x,p,f x),
      ⟨hx,mem_closedBall_zero_iff.mpr (control x hx p hp),abs_le.mp (bounded _ (kin hx))⟩,rfl⟩,
      mem_iInter₂.mpr (fun z hz => ?_)⟩,?_⟩
    · exact (eval_chartLift i x z p (f x)).trans_le (hp z hz)
    · simp [eval_chartLift]
  obtain ⟨x,hx⟩ := hne
  obtain ⟨v,hv,_⟩ := witness x hx
  let B : Body (n+1) := ⟨C,(convex_convexHull ℝ _).inter (convex_iInter fun z => convex_iInter fun _ => convH z),
    ca.inter_right (isClosed_iInter fun z => isClosed_iInter fun _ => closedH z),⟨v,hv⟩⟩
  refine ⟨B,inter_subset_left,?_⟩
  intro y hy
  obtain ⟨w,hw,eq⟩ := witness y hy
  apply le_antisymm ((support_le B (innerSL ℝ (chartVector i y))).mpr
    (fun _ hb => mem_iInter₂.mp hb.2 y (inc (kin hy))))
  exact eq ▸ le_support B (innerSL ℝ (chartVector i y)) hw

end AFEquality.Extrusion
