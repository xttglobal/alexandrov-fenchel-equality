/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FacePatches
import AFEquality.Approximation

/-! Stability of the whole exposed face in a prescribed open set when both
the body and the direction vary. -/
noncomputable section
namespace AFEquality
open Set Metric Filter
open scoped Topology RealInnerProductSpace
variable {n : ℕ}

theorem isClosed_body_incidence : IsClosed {z : Body n × Space n | z.2 ∈ z.1} := by
  have he : {z : Body n × Space n | z.2 ∈ z.1} =
      ⋂ L : Body n, {z | infDist z.2 (L : Set _) ≤ dist z.1 L} := by
    ext ⟨K,x⟩
    simp only [mem_iInter, mem_setOf_eq]
    constructor
    · intro hx L
      exact infDist_le_hausdorffDist_of_mem hx (ConvexBody.hausdorffEDist_ne_top (K := K) (L := L))
    · intro hh
      apply (K.isClosed.mem_iff_infDist_zero K.nonempty).mpr
      exact (by simpa using hh K : infDist x (K : Set _) ≤ 0).antisymm infDist_nonneg
  rw [he]
  exact isClosed_iInter fun L => isClosed_le ((continuous_infDist_pt _).comp continuous_snd)
    (continuous_fst.dist continuous_const)

theorem isOpen_joint_facePatch {P : Set (Space n)} (hP : IsOpen P) :
    IsOpen {z : Body n × Sphere n | z.2 ∈ facePatch z.1 P} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨K,u⟩ hu
  let B := K + ballBody n
  letI : CompactSpace (B : Set (Space n)) := isCompact_iff_compactSpace.mp B.isCompact
  let T := (Body n × Sphere n) × (B : Set (Space n))
  let G : Set T := {z | z.2.val ∈ z.1.1 ∧
    ⟪z.1.2.val,z.2.val⟫ = sphereSupport z.1.1 z.1.2 ∧ z.2.val ∉ P}
  have hx : Continuous (fun z : T => z.2.val) := continuous_subtype_val.comp continuous_snd
  have hK : Continuous (fun z : T => z.1.1) := continuous_fst.comp continuous_fst
  have hU : Continuous (fun z : T => z.1.2) := continuous_snd.comp continuous_fst
  have hG : IsClosed G := (isClosed_body_incidence.preimage (hK.prodMk hx)).inter
    ((isClosed_eq ((continuous_subtype_val.comp hU).inner hx)
      (((lipschitz_sphereSupport n).continuous.comp hK).eval hU)).inter
      (hP.isClosed_compl.preimage hx))
  have hproj : IsClosed (Prod.fst '' G) := isClosedMap_fst_of_compactSpace _ hG
  have hfree : (K,u) ∉ Prod.fst '' G := by
    rintro ⟨⟨p,x⟩,h,he⟩
    change p = (K,u) at he
    subst p
    exact h.2.2 (hu ⟨h.1,h.2.1⟩)
  have hdist : ∀ᶠ z : Body n × Sphere n in 𝓝 (K,u), dist z.1 K < 1 :=
    ((isOpen_ball.preimage continuous_fst).mem_nhds (show (K,u) ∈
      Prod.fst ⁻¹' ball K 1 from mem_ball_self zero_lt_one))
  filter_upwards [hproj.isOpen_compl.mem_nhds hfree, hdist] with z hz hd
  intro x hx'
  by_contra hn
  obtain ⟨y,hy,hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx'.1 hd
    (ConvexBody.hausdorffEDist_ne_top (K := z.1) (L := K))
  have hxB : x ∈ B := ⟨y,hy,x-y,mem_closedBall_zero_iff.mpr (by simpa [dist_eq_norm] using hxy.le),
    by abel⟩
  exact hz ⟨(z,⟨x,hxB⟩),⟨hx'.1,hx'.2,hn⟩,rfl⟩

theorem exists_uniform_face_patch (K : Body n) {P : Set (Space n)} (hP : IsOpen P)
    {H : Set (Sphere n)} (hH : IsCompact H) (sub : H ⊆ facePatch K P) :
    ∃ V : Set (Body n), ∃ W : Set (Sphere n), IsOpen V ∧ IsOpen W ∧ K ∈ V ∧ H ⊆ W ∧
      ∀ L ∈ V, W ⊆ facePatch L P := by
  obtain ⟨V,W,hV,hW,hm,hi,h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := K)) hH (isOpen_joint_facePatch hP)
    (by rintro ⟨_,v⟩ ⟨rfl,hv⟩; exact sub hv)
  exact ⟨V,W,hV,hW,hm (mem_singleton K),hi,fun L hL v hv => h (a := (L,v)) ⟨hL,hv⟩⟩

end AFEquality
