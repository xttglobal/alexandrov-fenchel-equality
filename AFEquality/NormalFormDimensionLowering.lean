/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NormalFormCubeCover
import AFEquality.NormalFormVoronoiCover
import AFEquality.NormalFormFiberCover

/-! The zero-dimensional-fibre case of dimension lowering needed in the
segment lemma, proved directly for the three-cube and a compact image in
three-space. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Metric Filter Cubical
open scoped Topology

/-- A continuous map on the three-cube whose image has empty interior has a
fibre containing a nontrivial connected set. The source and target metrics
may differ: the source uses the coordinate maximum metric. -/
theorem nontrivial_fiber_of_empty_interior (f : (Fin 3 → ℝ) → Space 3)
    (cf : ContinuousOn f (cube (Fin 3))) (empty : interior (f '' cube (Fin 3))=∅) :
    ∃ y ∈ f '' cube (Fin 3), ∃ T ⊆ cube (Fin 3) ∩ f ⁻¹' {y}, IsPreconnected T ∧
      ∃ u ∈ T, ∃ v ∈ T, u ≠ v := by
  classical
  let K := cube (Fin 3)
  let Y := f '' K
  have ck : IsCompact K := by rw [show K=cube (Fin 3) from rfl,cube,← pi_univ_Icc]; exact isCompact_univ_pi (fun _ => isCompact_Icc)
  have cy : IsCompact Y := ck.image_of_continuousOn cf
  by_contra absent
  have light (y : Y) : TotallyDisconnectedSpace (K ∩ f ⁻¹' {y.val} : Set _) := by
    apply totallyDisconnectedSpace_subtype_iff.mpr
    intro T sub pc u hu v hv
    by_contra ne
    exact absent ⟨y.val,y.property,T,sub,pc,u,hu,v,hv,ne⟩
  choose O n c D op inside small unique using fun y : Y =>
    small_pieces_near_fiber ck f cf y.val (light y) (r:=1/2) (by norm_num)
  obtain ⟨δ,hδ,window⟩ := lebesgue_number_lemma_of_metric cy op
    (fun z hz => mem_iUnion.mpr ⟨(⟨z,hz⟩ : Y),inside _⟩)
  obtain ⟨I,C,inY,cells,cover,noFour⟩ := fine_closed_cover_of_empty_interior cy empty hδ
  choose target within using fun i : I => window i.val (inY i)
  let J := Σ i : I, Fin (n (target i))
  let A (k : J) := (K ∩ f ⁻¹' C k.1) ∩ D (target k.1) k.2
  have closed (k : J) : IsClosed (A k) := (cf.preimage_isClosed_of_isClosed ck.isClosed
    (cells k.1).1).inter (small _ _).1
  have inO (i : I) {z} (hz : z ∈ C i) : z ∈ O (target i) := within i ((cells i).2 hz).2
  have covering (x) (hx : x ∈ K) : ∃ k : J, x ∈ A k := by
    obtain ⟨i,hi⟩ := cover _ (mem_image_of_mem _ hx)
    obtain ⟨l,hl,_⟩ := unique (target i) x hx (inO i hi)
    exact ⟨⟨i,l⟩,⟨hx,hi⟩,hl⟩
  have opposite (k : J) (i : Fin 3) (x) (hx : x ∈ A k) (z) (hz : z ∈ A k) (low : x i= -1) : z i ≠ 1 := by
    intro high
    have nearX : dist x (c (target k.1) k.2)≤1/2 := (small _ _).2 hx.2
    have nearZ : dist z (c (target k.1) k.2)≤1/2 := (small _ _).2 hz.2
    have sep := dist_le_pi_dist x z i
    rw [Real.dist_eq,low,high] at sep
    norm_num at sep
    linarith [dist_triangle_right x z (c (target k.1) k.2)]
  obtain ⟨x,hx,e,atX⟩ := cube_cover_multiplicity A closed covering opposite
  have forced (k l : J) (ak : x ∈ A k) (al : x ∈ A l) (eq : k.1=l.1) : k=l := by
    obtain ⟨i,k⟩ := k
    obtain ⟨j,l⟩ := l
    change i=j at eq
    subst j
    exact congrArg (Sigma.mk i) ((unique (target i) x hx (inO i ak.1.2)).unique ak.2 al.2)
  exact noFour (f x) ⟨⟨fun k => (e k).1,fun i j h => e.injective (forced _ _ (atX i) (atX j) h)⟩,
    fun k => (atX k).1.2⟩

end AFEquality.RuledQuadric
