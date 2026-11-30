/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CriticalSliceBalance
import AFEquality.ThreeDimensionalBlock

/-! Reconstruction of the null-pair decomposition on each generic
equatorial slice from the lower-dimensional critical theorem. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory Filter FacetMatrix.SimpleFacetChart
open scoped RealInnerProductSpace
variable {k : ℕ}

theorem segment_support_in_equator (D : Fin k → Body (k+3)) (u : Sphere (k+3)) :
    (quadraticArea D (segmentBody 0 u.val) (ballBody _)).support ⊆ tangentEquator u ''
      (mixedAreaMeasure (Fin.cons (ballBody _) (projectedTail D u))).toMeasure.support := by
  let F := (mixedAreaMeasure (Fin.cons (ballBody _) (projectedTail D u))).toMeasure.support
  let π := linearImage (tangentCoordinates u)
  let C : Fin (k+1) → Body (k+3) := Fin.cons (ballBody _) D
  have proj : (fun i => π (C i)) = Fin.cons (ballBody _) (projectedTail D u) :=
    funext fun i => Fin.cases (tangent_ball u) (fun _ => rfl) i
  have closed : IsClosed (tangentEquator u '' F) := (Measure.isClosed_support.isCompact.image (continuous_tangentEquator u)).isClosed
  apply Measure.support_subset_of_isClosed closed
  change tangentEquator u '' F ∈ ae (mixedAreaMeasure (Fin.cons (segmentBody 0 u.val) C)).toMeasure
  rw [canonical_area_unitSegment,show linearImage (tangentCoordinates u)=π from rfl,proj]
  apply Measure.ae_smul_measure_le
  apply (mem_ae_map_iff (continuous_tangentEquator u).measurable.aemeasurable closed.measurableSet).mpr
  exact Filter.mem_of_superset Measure.support_mem_ae fun z hz => mem_image_of_mem _ hz

theorem critical_slice_transfer (H : Body (k+3)) (D : Fin k → Body (k+3)) (hc : CriticalCollection (Fin.cons H D))
    (G : BlockIndex (Fin.cons H D)) (head : 0 ∈ G.val) (u : Sphere (k+3))
    (hu : u.val ∈ (affineSpan ℝ (H : Set (Space (k+3)))).direction) (good : GenericForTail H D u.val)
    (X Y : Body (k+3)) (null : ∀ T, afVolume T X (Fin.cons H D)=afVolume T Y (Fin.cons H D))
    (dom : quadraticArea D X X+quadraticArea D Y Y ≤ quadraticArea D X Y+quadraticArea D X Y)
    (recur : ∀ P Q : Body (k+2), (mixedAreaMeasure (Fin.cons P (projectedTail D u))).toMeasure=
      (mixedAreaMeasure (Fin.cons Q (projectedTail D u))).toMeasure → SignedBlockDecomposition (projectedTail D u) P Q) :
    ∃ (s : Space (k+3)) (b : (I : BlockIndex (Fin.cons H D)) → BalancedBlock I), ∀ w ∈
      (quadraticArea D (segmentBody 0 u.val) (ballBody _)).support, h X w.val-h Y w.val=⟪w.val,s⟫+∑ I, (b I).eval w.val := by
  classical
  let C : Fin (k+1) → Body (k+3) := Fin.cons H D
  let E := projectedTail D u
  let L := tangentCoordinates u
  let π := linearImage L
  obtain ⟨a,prop⟩ := critical_projected_proportional H X Y D hc null dom u hu
  obtain ⟨P,Q,nq,values⟩ := proportional_to_null_pair E (π X) (π Y) (π H) a prop
  obtain ⟨s,g,rep⟩ := recur P Q nq
  let e := blockTraceEquiv H D hc u hu good
  let survives := fun I : BlockIndex C => (dropHeadIndices I.val).Nonempty
  let part := fun (I : BlockIndex C) (z : Sphere (k+2)) =>
    if h : survives I then (g (e ⟨I,h⟩)).eval z.val else 0
  have total (z : Sphere (k+2)) : (∑ I, part I z)=∑ J, (g J).eval z.val := by
    have sum := Fintype.sum_subtype_add_sum_subtype survives (fun I => part I z)
    have no (I : {I : BlockIndex C // ¬ survives I}) : part I.val z=0 := dif_neg I.property
    simp only [no,Finset.sum_const_zero,add_zero] at sum
    rw [← sum,← e.sum_comp (fun J => (g J).eval z.val)]
    exact Finset.sum_congr rfl fun I _ => dif_pos I.property
  have forHead : ∃ (t : Space (k+3)) (b : BalancedBlock G), ∀ z : Sphere (k+2),
      part G z+a*h H (tangentEquator u z).val=⟪(tangentEquator u z).val,t⟫+b.eval (tangentEquator u z).val := by
    by_cases hs : survives G
    · let I : SurvivingBlocks H D := ⟨G,hs⟩
      obtain ⟨M,N,pm,qn⟩ := lift_head_bodies H D hc u hu good I head (g (e I))
      obtain ⟨t,b,eq⟩ := balance_head_on_slice H D hc G head u hu M N a
      refine ⟨t,b,fun z => ?_⟩
      have val := eq z
      dsimp only at val
      rw [h_tangentEquator u (G.embed M),h_tangentEquator u (G.embed N),pm,qn] at val
      exact (show part G z=(g (e I)).eval z.val from dif_pos hs) ▸ val
    · obtain ⟨t,b,eq⟩ := balance_head_on_slice H D hc G head u hu 0 0 a
      exact ⟨t,b,fun z => by simpa only [part,dif_neg hs,sub_self] using eq z⟩
  have each (I : BlockIndex C) : ∃ (t : Space (k+3)) (b : BalancedBlock I), ∀ z : Sphere (k+2),
      part I z+(if I=G then a*h H (tangentEquator u z).val else 0)=⟪(tangentEquator u z).val,t⟫+b.eval (tangentEquator u z).val := by
    by_cases isHead : I=G
    · subst I
      simpa only [eq_self,if_true] using forHead
    · have hs : survives I := other_block_survives hc G I head isHead
      let I' : SurvivingBlocks H D := ⟨I,hs⟩
      obtain ⟨b,pm,qn⟩ := lift_off_block H D hc u hu good I' (other_block_missing_head hc G I head isHead) (g (e I'))
      refine ⟨0,b,fun z => ?_⟩
      rw [if_neg isHead,add_zero,inner_zero_right,zero_add]
      change part I z=h (I.embed b.P) (tangentEquator u z).val-h (I.embed b.Q) (tangentEquator u z).val
      rw [h_tangentEquator,h_tangentEquator,pm,qn]
      exact dif_pos hs
  choose t b law using each
  refine ⟨liftTangent u s+∑ I, t I,b,fun w hw => ?_⟩
  obtain ⟨z,hz,rfl⟩ := segment_support_in_equator D u hw
  have big := Finset.sum_congr (s₁:=Finset.univ) rfl (fun I _ => law I z)
  simp only [Finset.sum_add_distrib,total,Finset.sum_ite_eq',Finset.mem_univ,if_true] at big
  rw [h_tangentEquator,h_tangentEquator,inner_add_right,inner_liftTangent,inner_sum]
  have projH := h_tangentEquator u H z
  have f := values z.val
  rw [rep z hz] at f
  rw [projH] at big
  change h (π X) z.val-h (π Y) z.val=_
  change (∑ J, (g J).eval z.val)+a*h (π H) z.val=_ at big
  linear_combination f+big

end AFEquality.SubspaceProduct
