/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallEdgeTensor
import AFEquality.WallSlopes

/-! Uniform first-order approximation at an affine edge by its extreme
supporting slopes. These estimates hold for nonsmooth convex functions. -/

noncomputable section
namespace AFEquality.WallEdge
open Set Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Compactness of the subgradient graph gives a uniform normal expansion
on any compact set carrying the same extremal supporting slope. -/
theorem uniform_normal_remainder {Ω K : Set E} (op : IsOpen Ω) (ck : IsCompact K)
    (inside : K ⊆ Ω) {u : E → ℝ} (cv : ConvexOn ℝ Ω u)
    {v : E} (hv : ‖v‖=1) (p : E →L[ℝ] ℝ)
    (supports : ∀ x ∈ K, p ∈ subgradOn Ω u x)
    (maximal : ∀ x ∈ K, ∀ q ∈ subgradOn Ω u x, q v ≤ p v)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ t ∈ Icc 0 δ, x+t • v ∈ Ω ∧
      0 ≤ u (x+t • v)-u x-t*p v ∧ u (x+t • v)-u x-t*p v ≤ t*ε := by
  obtain ⟨r,hr,inc⟩ := ck.exists_cthickening_subset_open op inside
  let K' := cthickening r K
  let Γ := {z : E × (E →L[ℝ] ℝ) | z.1 ∈ K' ∧ z.2 ∈ subgradOn Ω u z.1}
  have comp : IsCompact Γ := compact_subgradOn_graph op ck.cthickening inc cv
  let bad := Prod.fst '' (Γ ∩ {z : E × (E →L[ℝ] ℝ) | p v + ε ≤ z.2 v})
  have closed : IsClosed bad := ((comp.inter_right (isClosed_le continuous_const
    (continuous_snd.clm_apply continuous_const))).image continuous_fst).isClosed
  have away : K ⊆ badᶜ := by
    rintro _ hx ⟨⟨x,q⟩,⟨⟨_,hq⟩,hle⟩,rfl⟩
    exact (not_le.mpr ((maximal x hx q hq).trans_lt (lt_add_of_pos_right _ he))) hle
  obtain ⟨d,hd,hgood⟩ := ck.exists_cthickening_subset_open closed.isOpen_compl away
  refine ⟨min r d,lt_min hr hd,?_⟩
  intro x hx t ht
  let y := x+t • v
  have disty : dist y x=t := by simp [y,dist_eq_norm,norm_smul,abs_of_nonneg ht.1,hv]
  have yr : y ∈ K' := closedBall_subset_cthickening hx r
    (mem_closedBall.mpr (disty ▸ ht.2.trans (min_le_left _ _)))
  have yg : y ∉ bad := hgood (closedBall_subset_cthickening hx d
    (mem_closedBall.mpr (disty ▸ ht.2.trans (min_le_right _ _))))
  obtain ⟨q,hq⟩ := subgradOn_nonempty op cv (inc yr)
  have upper : q v ≤ p v+ε := le_of_not_ge (fun h => yg ⟨(y,q),⟨⟨yr,hq⟩,h⟩,rfl⟩)
  have lo := supports x hx y (inc yr)
  have hi := hq x (inside hx)
  simp only [y,add_sub_cancel_left,map_smul,smul_eq_mul] at lo
  rw [show x-y = -(t • v) by dsimp [y]; abel,map_neg,map_smul,smul_eq_mul] at hi
  exact ⟨inc yr,by linarith only [lo],by nlinarith only [hi,mul_le_mul_of_nonneg_left upper ht.1]⟩

/-- Both normal extremizers are attained and work simultaneously along the
whole compact subedge. Their difference is the width β of the hinge. -/
theorem affine_edge_hinge {n : ℕ} {Ω e K : Set (Space n)} (op : IsOpen Ω) (ck : IsCompact K)
    (Ke : K ⊆ intrinsicInterior ℝ e) (eΩ : e ⊆ Ω) {u : Space n → ℝ} (cv : ConvexOn ℝ Ω u)
    (a : Space n →L[ℝ] ℝ) (b : ℝ) (aff : EqOn u (fun x => a x+b) e)
    {x₀ : Space n} (xmem : x₀ ∈ intrinsicInterior ℝ e) {v : Space n} (hv : ‖v‖=1) :
    ∃ p q : Space n →L[ℝ] ℝ, p ∈ subgradOn Ω u x₀ ∧ q ∈ subgradOn Ω u x₀ ∧
      (∀ h ∈ subgradOn Ω u x₀, p v ≤ h v ∧ h v ≤ q v) ∧
      ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ x ∈ K, ∀ t ∈ Icc 0 δ,
        |u (x+t • v)-u x-t*q v| ≤ t*ε ∧ |u (x-t • v)-u x+t*p v| ≤ t*ε := by
  have xΩ := eΩ (intrinsicInterior_subset xmem)
  have cmp := Separator.subgradOn_compact_at op cv xΩ
  have ne := subgradOn_nonempty op cv xΩ
  have ct : Continuous (fun p : Space n →L[ℝ] ℝ => p v) := continuous_id.clm_apply continuous_const
  obtain ⟨p,hp,least⟩ := cmp.exists_isMinOn ne ct.continuousOn
  obtain ⟨q,hq,most⟩ := cmp.exists_isMaxOn ne ct.continuousOn
  have eq (x) (hx : x ∈ K) : subgradOn Ω u x = subgradOn Ω u x₀ :=
    subgradOn_eq_on_affine_edge op eΩ cv a b aff (Ke hx) xmem
  have inc : K ⊆ Ω := Ke.trans (intrinsicInterior_subset.trans eΩ)
  refine ⟨p,q,hp,hq,fun h hh => ⟨least hh,most hh⟩,?_⟩
  intro ε he
  obtain ⟨d,hd,pos⟩ := uniform_normal_remainder op ck inc cv hv q
    (fun x hx => (eq x hx).symm ▸ hq) (fun x hx h hh => most (eq x hx ▸ hh)) he
  obtain ⟨g,hg,neg⟩ := uniform_normal_remainder op ck inc cv (v := -v) (by simpa using hv) p
    (fun x hx => (eq x hx).symm ▸ hp) (fun x hx h hh => by
      have bound : p v ≤ h v := least (eq x hx ▸ hh)
      simpa using neg_le_neg bound) he
  refine ⟨min d g,lt_min hd hg,?_⟩
  intro x hx t ht
  have f := (pos x hx t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩).2
  have l := (neg x hx t ⟨ht.1,ht.2.trans (min_le_right _ _)⟩).2
  have lo := abs_of_nonneg l.1 ▸ l.2
  exact ⟨by simpa only [abs_of_nonneg f.1] using f.2, by simpa [sub_eq_add_neg] using lo⟩

end AFEquality.WallEdge
