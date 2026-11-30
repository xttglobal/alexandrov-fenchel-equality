/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledQuadricStrip
import AFEquality.DenseFlatProbes

/-! Affine planes and finite slices of projective planes, for testing
nonplanarity of a strip in its original Euclidean coordinates. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Metric Module

theorem affine_plane_of_homogeneous {H : Submodule ℝ Homogeneous} (dim : finrank ℝ H≤3)
    {o : Space 3} (finitePt : (o,1) ∈ H) :
    ∃ A : AffineSubspace ℝ (Space 3), finrank ℝ A.direction=2 ∧
      ∀ x : Space 3, (x,1) ∈ H → x∈A := by
  have proper : H≠⊤ := by
    intro h
    rw [h,finrank_top] at dim
    simp [Homogeneous,finrank_prod,finrank_euclideanSpace_fin] at dim
  obtain ⟨v,out⟩ := SetLike.exists_not_mem_of_ne_top H proper rfl
  have separates := mt ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff H v).mp) out
  push_neg at separates
  obtain ⟨l,hl,nz⟩ := separates
  have kernel : H ≤ l.ker := (H.mem_dualAnnihilator l).mp hl
  let p := l.comp (LinearMap.inl ℝ (Space 3) ℝ)
  have atO : l (o,1)=0 := kernel finitePt
  have decompose (x : Homogeneous) : x=(x.1-x.2 • o,0)+x.2 • (o,1) := by
    ext <;> simp
  have pn : p ≠ 0 := by
    intro z
    have zero (x : Space 3) : l (x,0)=0 := by change p x=0; rw [z]; rfl
    apply nz
    rw [decompose v,l.map_add,zero,map_smul,atO,smul_zero,add_zero]
  refine ⟨AffineSubspace.mk' o p.ker,?_,?_⟩
  · have rank := Module.Dual.finrank_ker_add_one_of_ne_zero pn
    rw [AffineSubspace.direction_mk']
    simp [finrank_euclideanSpace_fin] at rank
    omega
  · intro x hx
    apply AffineSubspace.mem_mk'.mpr
    change l (x-o,0)=0
    have h : l (x,1)=0 := kernel hx
    have sub : ((x-o,0) : Homogeneous)=(x,1)-(o,1) := by ext <;> simp
    rw [sub,l.map_sub,h,atO,sub_zero]

theorem nonplanar_fibres_of_affine {I : Set ℝ} (some : I.Nonempty)
    (stem dir : ℝ → Space 3)
    (nonplanar : ∀ A : AffineSubspace ℝ (Space 3), finrank ℝ A.direction=2 →
      ¬∀ s ∈ I, affineLine (stem s) (dir s) ⊆ A) :
    ∀ H : Submodule ℝ Homogeneous, finrank ℝ H≤3 →
      ∃ s ∈ I, ∃ z ∈ affineLine (stem s) (dir s), (z,1) ∉ H := by
  intro H dim
  by_contra! all
  obtain ⟨s,si⟩ := some
  obtain ⟨A,rank,contains⟩ := affine_plane_of_homogeneous dim
    (all s si (stem s) ⟨0,by simp⟩)
  exact nonplanar A rank fun q hq z hz => contains z (all q hq z hz)

end AFEquality.RuledQuadric
