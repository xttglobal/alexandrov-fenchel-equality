/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ConjugateHessianDisintegrationDensity
import AFEquality.NullExtremeInteriorContact
import AFEquality.NullExtremeInteriorAffinity
import AFEquality.WallEdgeAffinity

/-! The compact conjugates and nonzero label measure on the original chord patch. -/

noncomputable section
namespace AFEquality.ConjugateHessianDisintegration
open Set Metric Filter MeasureTheory NullExtremeInterior Extrusion Extrusion.WallLeaf WallEdge
open scoped Topology RealInnerProductSpace

/-- A restriction of the primal function to the closed transversal. -/
def physicalSlice {Ω : Set (Space 3)} {f : Space 3 → ℝ} (P : ChordPatch Ω f)
    (op : IsOpen Ω) (cv : ConvexOn ℝ Ω f) {K : Set (Space 2)}
    (ck : Convex ℝ K) (comp : IsCompact K) (ne : K.Nonempty)
    (s : ℝ) (fit : ∀ y ∈ K, atHeight y s ∈ P.O) : Slice K where
  f y := f (atHeight y s)
  compact := comp
  nonempty := ne
  continuous := (cv.continuousOn op).comp
    ((continuous_atHeight.comp (continuous_id.prodMk continuous_const)).continuousOn) (fun y hy => P.inside (fit y hy))
  strict := P.strict_slice op cv ck s fit

/-- All slopes above the smaller disk fit in one dual window, including
the slopes at nondifferentiability points. -/
theorem exists_dual_window {K : Set (Space 2)} (S : Slice K) {C Y : Set (Space 2)}
    (comp : IsCompact C) (inc : Y ⊆ C) (inside : C ⊆ interior K) :
    ∃ W : MixedChartWindow 2, S.point ⁻¹' Y ⊆ interior W.region := by
  obtain ⟨R,bound⟩ := bounded_subgradOn isOpen_interior comp inside
    (S.strict.convexOn.subset interior_subset S.strict.1.interior)
  let r := max R 0+1
  have pos : 0 < r := by dsimp [r]; positivity
  let W : MixedChartWindow 2 := ⟨univ,isOpen_univ,convex_univ,closedBall 0 r,
    isCompact_closedBall ..,⟨0,mem_closedBall_self pos.le⟩,subset_univ _⟩
  refine ⟨W,?_⟩
  intro p hp
  have src := (S.point_eq_iff (S.point_mem p)).mp (rfl : S.point p=S.point p)
  have small := bound (S.point p) (inc hp) (innerSL ℝ p) (fun y hy => src y (interior_subset hy))
  change ‖(InnerProductSpace.toDual ℝ (Space 2)) p‖ ≤ R at small
  rw [LinearIsometryEquiv.norm_map] at small
  change p ∈ interior (closedBall 0 r)
  rw [interior_closedBall _ pos.ne',mem_ball_zero_iff]
  exact small.trans_lt ((le_max_left R 0).trans_lt (lt_add_one _))

private theorem not_zero_hessian {f : Space 2 → ℝ} {Y : Set (Space 2)}
    (op : IsOpen Y) (cv : StrictConvexOn ℝ Y f) {d : ℝ} (pos : 0<d)
    (inside : ∀ s ∈ Icc (-d) d, WallEdge.point s 0 ∈ Y) :
    ¬ IsHessianOn (fun _ _ => 0) f Y := by
  intro hh
  have z : 0 ∈ Icc (-d) d := ⟨by linarith,pos.le⟩
  have sec := convex_secant_of_normal_row op hh cv.convexOn
    (fun ζ _ => by simp [action,WallEdge.restrict,WallEdge.cofactor,Fin.sum_univ_two]) inside z
  have ne : WallEdge.point (-d) 0 ≠ WallEdge.point d 0 := by
    intro h
    have v := congrArg (fun x : Space 2 => x 0) h
    simp [WallEdge.point] at v
    linarith
  have strict := cv.2 (inside (-d) ⟨le_rfl,by linarith⟩) (inside d ⟨by linarith,le_rfl⟩)
    ne (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  have mid : (1/2:ℝ) • WallEdge.point (-d) 0+(1/2:ℝ) • WallEdge.point d 0=WallEdge.point 0 0 := by
    ext j; fin_cases j <;> simp [WallEdge.point] <;> ring
  rw [mid] at strict
  simp only [smul_eq_mul] at strict
  nlinarith only [sec,mul_pos pos (sub_pos.mpr strict)]

theorem labelMeasure_ne_zero {K : Set (Space 2)} (S : Slice K)
    (V W : MixedChartWindow 2) (i j : Fin 3) (f : V.Entry) {Y : Set (Space 2)}
    (op : IsOpen Y) (cv : Convex ℝ Y) {d : ℝ} (pos : 0<d)
    (segment : ∀ s ∈ Icc (-d) d, WallEdge.point s 0 ∈ Y)
    (pr : Y ⊆ interior V.region) (ins : Y ⊆ interior K)
    (du : S.point ⁻¹' Y ⊆ interior W.region)
    (hf : ∀ x ∈ Y, f.val =ᶠ[𝓝 x] S.f) {L R : Slice K} (l r : ℝ)
    (points : ∀ p ∈ S.point ⁻¹' Y, S.point p=l • L.point p+r • R.point p) :
    labelMeasure W j L R S.point (S.point ⁻¹' Y) ≠ 0 := by
  let G := S.point ⁻¹' Y
  have oG : IsOpen G := op.preimage S.continuous_point
  intro eq
  have massL : endpointTrace W j L S.point G=0 := le_antisymm ((Measure.le_add_right le_rfl).trans_eq eq) bot_le
  have massR : endpointTrace W j R S.point G=0 := le_antisymm ((Measure.le_add_left le_rfl).trans_eq eq) bot_le
  have vanish (T : Slice K) (ht : endpointTrace W j T S.point G=0) (a b : Fin 2)
      {D : Set (Space 2)} (ms : MeasurableSet D) (sub : D ⊆ Y) :
      dualHessian W j T a b (S.point ⁻¹' D) = 0 := by
    have h := endpoint_dom W j T S.continuous_point.measurable oG.measurableSet a b ms
    rw [endpoint_apply W j T S.continuous_point.measurable oG.measurableSet a b ms,
      inter_eq_left.mpr (preimage_mono sub),ht] at h
    simpa using h
  have zero {D : Set (Space 2)} (ms : MeasurableSet D) (sub : D ⊆ Y) (a b : Fin 2) :
      dualHessian W j S a b (S.point ⁻¹' D)=0 := by
    rw [dualHessian_affine W j L R S oG du l r points _ _ (ms.preimage S.continuous_point.measurable)
      (preimage_mono sub),vanish L massL _ _ ms sub,vanish R massR _ _ ms sub,mul_zero,mul_zero,add_zero]
  have hess (a b : Fin 2) : (planarHessian V i f a b).restrict Y=0 := by
    ext D ms
    let A := D ∩ Y
    have mA : MeasurableSet A := ms.inter op.measurableSet
    have sub : A ⊆ Y := inter_subset_right
    rw [VectorMeasure.restrict_apply _ op.measurableSet ms,_root_.zero_apply]
    rw [planar_duality S V W i j f (dualEntry W S) mA (sub.trans pr) (sub.trans ins)
      ((preimage_mono sub).trans du) (fun x hx => hf x (sub hx)) (fun _ _ => EventuallyEq.rfl)]
    have q := zero mA sub
    unfold dualHessian at q
    fin_cases a <;> fin_cases b <;> simp [WallEdge.cofactor,q]
  apply not_zero_hessian op (S.strict.subset (ins.trans interior_subset) cv) pos segment
  intro a b ζ test
  have hh := planarHessian_distribution V i f a b ζ ⟨test.1,test.2.1,test.2.2.trans pr⟩
  have loc : (∫ᵛ x in Y, ζ x ∂•(planarHessian V i f a b)) = ∫ᵛ x, ζ x ∂•(planarHessian V i f a b) :=
    VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero op.measurableSet
    (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (test.2.2 h)))
  rw [← loc,hess] at hh
  rw [hh]
  apply integral_congr_ae (ae_of_all _ ?_)
  intro x
  by_cases hx : x ∈ Y
  · rw [(hf x hx).eq_of_nhds]
  · rw [image_eq_zero_of_notMem_tsupport (f:=partialD a (partialD b ζ))
      (fun h => hx (((test.partialD b).partialD a).2.2 h)),mul_zero,mul_zero]

end AFEquality.ConjugateHessianDisintegration
