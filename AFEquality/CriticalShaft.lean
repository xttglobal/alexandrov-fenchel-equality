/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SignedCriticalBlocks
import AFEquality.MaximalBlockSupport
import AFEquality.SegmentSupportCover

/-! The common support on which every generic slice must agree. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory FacetMatrix.SimpleFacetChart
open scoped RealInnerProductSpace
variable {k n : ℕ}

def BlockIndex.body {C : Fin k → Body (k+2)} (I : BlockIndex C) := ∑ j ∈ I.val, C j

def BlockIndex.commonSupport {C : Fin k → Body (k+2)} (I : BlockIndex C) :=
  (mixedAreaMeasure (Fin.cons I.body C)).toMeasure.support

theorem BlockIndex.body_direction {C : Fin k → Body (k+2)} (I : BlockIndex C) :
    (affineSpan ℝ (I.body : Set (Space (k+2)))).direction = collectionSpan C I.val := by
  rw [direction_affineSpan,collectionSpan_eq_sum_direction]
  rfl

theorem BlockIndex.common_support_spans {C : Fin k → Body (k+2)} (hc : CriticalCollection C) (I : BlockIndex C) :
    Submodule.span ℝ (((↑) : Sphere (k+2) → Space (k+2)) '' I.commonSupport) = (collectionSpan C I.val)ᗮ := by
  apply (maximal_block_support_span C hc I.val I.property I.body I.body_direction.le ?_).2
  rw [I.body_direction]
  change 0 < collectionRank C I.val
  rw [I.property.2.1]
  omega

theorem BlockIndex.common_support_mem {C : Fin k → Body (k+2)} (hc : CriticalCollection C) (I : BlockIndex C)
    {u : Sphere (k+2)} (mem : u ∈ I.commonSupport) : u.val ∈ (collectionSpan C I.val)ᗮ :=
  (I.common_support_spans hc).le (Submodule.subset_span (mem_image_of_mem _ mem))

theorem BlockIndex.perpendicular_common_support {C : Fin k → Body (k+2)} (hc : CriticalCollection C)
    (I : BlockIndex C) (w : Space (k+2)) (vanish : ∀ u ∈ I.commonSupport, ⟪u.val,w⟫=0) :
    w ∈ collectionSpan C I.val := by
  have perp : w ∈ (Submodule.span ℝ (((↑) : Sphere (k+2) → Space (k+2)) '' I.commonSupport))ᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro x hx
    have ker : Submodule.span ℝ (((↑) : Sphere (k+2) → Space (k+2)) '' I.commonSupport) ≤ (innerSL ℝ w).toLinearMap.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u,hu,rfl⟩
      exact (real_inner_comm u.val w).trans (vanish u hu)
    exact (real_inner_comm w x).trans (ker hx)
  rwa [I.common_support_spans hc,Submodule.orthogonal_orthogonal] at perp

theorem BalancedBlock.zero_on_own_common_support {C : Fin k → Body (k+2)} (hc : CriticalCollection C)
    {I : BlockIndex C} (g : BalancedBlock I) {u : Sphere (k+2)} (hu : u ∈ I.commonSupport) : g.eval u.val = 0 := by
  let S := collectionSpan C I.val
  have perp := I.common_support_mem hc hu
  have zero : orthogonalCoordinates S I.property.2.1 u.val = 0 := by
    change ((stdOrthonormalBasis ℝ S).reindex (finCongr I.property.2.1)).repr (S.orthogonalProjectionOnto u.val)=0
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr perp,map_zero]
  have h0 (P : Body (I.val.card+1)) : h P 0=0 := by simpa using h_smul_normal P (0:Space (I.val.card+1)) (c:=0) le_rfl
  change h (includeBody S I.property.2.1 g.P) u.val-h (includeBody S I.property.2.1 g.Q) u.val=0
  rw [h_includeBody,h_includeBody,zero,h0,h0,sub_zero]

theorem segment_direction_inside {S : Submodule ℝ (Space n)} {v : Space n} (mem : v ∈ S) :
    (affineSpan ℝ (segmentBody 0 v : Set (Space n))).direction ≤ S :=
  (AffineSubspace.direction_le (affineSpan_le_of_subset_coe (s₁:=S.toAffineSubspace)
    (S.convex.segment_subset (S.zero_mem) mem))).trans_eq S.toAffineSubspace_direction

theorem segment_direction_positive {v : Space n} (ne : v ≠ 0) :
    0 < Module.finrank ℝ (affineSpan ℝ (segmentBody 0 v : Set (Space n))).direction := by
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  have hv : v ∈ (affineSpan ℝ (segmentBody 0 v : Set (Space n))).direction := by
    rw [direction_affineSpan]
    simpa using vsub_mem_vectorSpan ℝ (s:=(segmentBody 0 v : Set (Space n))) (right_mem_segment ..) (left_mem_segment ..)
  exact ⟨⟨v,hv⟩,fun eq => ne (congrArg Subtype.val eq)⟩

theorem BlockIndex.common_support_nonpoint {C : Fin k → Body (k+2)} (I : BlockIndex C)
    (hc : CriticalCollection C) (K : Body (k+2)) (inside : (affineSpan ℝ (K : Set (Space (k+2)))).direction ≤ collectionSpan C I.val)
    (pos : 0 < Module.finrank ℝ (affineSpan ℝ (K : Set (Space (k+2)))).direction) :
    I.commonSupport=(mixedAreaMeasure (Fin.cons K C)).toMeasure.support := by
  have bpos : 0 < Module.finrank ℝ (affineSpan ℝ (I.body : Set (Space (k+2)))).direction := by
    rw [I.body_direction]
    change 0 < collectionRank C I.val
    rw [I.property.2.1]
    exact Nat.zero_lt_succ _
  exact (maximal_block_support_span C hc I.val I.property I.body I.body_direction.le bpos).1.trans
    (maximal_block_support_span C hc I.val I.property K inside pos).1.symm

set_option maxHeartbeats 800000 in
theorem common_support_subset_segment (H : Body (k+3)) (D : Fin k → Body (k+3))
    (hc : CriticalCollection (Fin.cons H D)) (I : BlockIndex (Fin.cons H D)) (head : 0 ∈ I.val)
    (v : Sphere (k+3)) (hv : v.val ∈ (affineSpan ℝ (H : Set (Space (k+3)))).direction) :
    I.commonSupport ⊆ (quadraticArea D (segmentBody 0 v.val) (ballBody _)).support := by
  let C : Fin (k+1) → Body (k+3) := Fin.cons H D
  let S := collectionSpan C I.val
  have slot (i : Fin (k+1)) (mem : i ∈ I.val) : (affineSpan ℝ (C i : Set (Space (k+3)))).direction ≤ S :=
    Finset.le_sup (f:=fun j => (affineSpan ℝ (C j : Set (Space (k+3)))).direction) mem
  have Hle := slot 0 head
  have nz : v.val ≠ 0 := fun e => by
    have h := mem_sphere_zero_iff_norm.mp v.property
    rw [e,norm_zero] at h
    exact zero_ne_one h
  have dir := segment_direction_inside (S:=S) (Hle hv)
  have eq := BlockIndex.common_support_nonpoint (C:=C) I hc (segmentBody 0 v.val) dir (segment_direction_positive nz)
  have final := quadraticArea_support_subset_ball D (segmentBody 0 v.val) H
  change (mixedAreaMeasure (Fin.cons (segmentBody 0 v.val) C)).toMeasure.support ⊆ _ at final
  exact eq.le.trans final

end AFEquality.SubspaceProduct
