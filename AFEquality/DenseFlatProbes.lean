/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CommonFlatPatches
import AFEquality.FlatTransversals
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Countable probe configurations for all relatively open hyperplane
discs. Directions and ray origins can be chosen from a fixed dense set. -/

noncomputable section
namespace AFEquality.Separator
open Set Metric Filter Module
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_normal_of_codim_one (V : Submodule ℝ E) (codim : finrank ℝ V + 1 = finrank ℝ E) :
    ∃ p : E →L[ℝ] ℝ, p ≠ 0 ∧ p.toLinearMap.ker = V := by
  have proper : V ≠ ⊤ := by intro e; rw [e,finrank_top] at codim; omega
  obtain ⟨y,hy⟩ := SetLike.exists_not_mem_of_ne_top V proper rfl
  have exists_normal := mt ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V y).mp) hy
  push_neg at exists_normal
  obtain ⟨l,hl,nz⟩ := exists_normal
  have ne : l ≠ 0 := fun e => nz (by rw [e]; rfl)
  have inc : V ≤ l.ker := (V.mem_dualAnnihilator l).mp hl
  have rank := l.finrank_ker_add_one_of_ne_zero ne
  exact ⟨l.toContinuousLinearMap,fun e => ne (congrArg ContinuousLinearMap.toLinearMap e),
    (Submodule.eq_of_le_of_finrank_le inc (by omega)).symm⟩

theorem exists_positive_probe_basis {D : Set E} (hd : Dense D) (p : E →L[ℝ] ℝ) (hp : p ≠ 0) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, ∀ i, b i ∈ D ∧ 0 < p (b i) := by
  classical
  let H := {v : E | 0 < p v}
  have ho : IsOpen H := isOpen_lt continuous_const p.continuous
  have ne : p.toLinearMap ≠ 0 := fun e => hp (ContinuousLinearMap.ext fun v => congrArg (fun f : E →ₗ[ℝ] ℝ => f v) e)
  obtain ⟨u,hu⟩ := LinearMap.surjective ne (1:ℝ)
  have pos : u ∈ H := by change 0 < p.toLinearMap u; rw [hu]; norm_num
  let V := Submodule.span ℝ (H ∩ D)
  have sub : H ⊆ (V : Set E) := (hd.open_subset_closure_inter ho).trans
    (closure_minimal Submodule.subset_span V.closed_of_finiteDimensional)
  have top := V.eq_top_of_nonempty_interior' ⟨u,interior_maximal sub ho pos⟩
  obtain ⟨A,hA,span,ind⟩ := exists_linearIndependent ℝ (H ∩ D)
  have full : ⊤ ≤ Submodule.span ℝ (range ((↑) : A → E)) := by
    rw [Subtype.range_coe,span]
    exact top.ge
  let b := Basis.mk ind full
  letI := FiniteDimensional.fintypeBasisIndex b
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  refine ⟨b.reindex e,fun i => ?_⟩
  simpa only [Basis.reindex_apply,b,Basis.mk_apply] using
    (show ((e.symm i):E) ∈ D ∧ 0 < p (e.symm i) from ⟨(hA (e.symm i).property).2,(hA (e.symm i).property).1⟩)

/-- One member of the fixed countable family of origins and frames
meets a prescribed hyperplane disc on every positive ray. -/
theorem dense_probes_hit_patch {D : Set E} (hd : Dense D) (x : E) (V : Submodule ℝ E)
    (codim : finrank ℝ V + 1 = finrank ℝ E) {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ D, ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, (∀ i, b i ∈ D) ∧
      ∃ t : Fin (finrank ℝ E) → ℝ, (∀ i, 0 < t i) ∧
        ∀ i, ∃ w ∈ ball (0:V) r, z+t i • b i = x+(w:E) := by
  obtain ⟨p,pn,ker⟩ := exists_normal_of_codim_one V codim
  obtain ⟨b,hb⟩ := exists_positive_probe_basis hd p pn
  let t (z : E) (i : Fin (finrank ℝ E)) := (p x-p z)/p (b i)
  have near (i) : ∀ᶠ z in 𝓝 x, z+t z i • b i ∈ ball x r := by
    have c : Continuous (fun z : E => z+t z i • b i) := by dsimp [t]; fun_prop
    apply (c.tendsto x)
    simpa [t] using isOpen_ball.mem_nhds (mem_ball_self hr : x ∈ ball x r)
  obtain ⟨ε,he,good⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr near)
  have even : 0 < finrank ℝ E := by omega
  let i : Fin (finrank ℝ E) := ⟨0,even⟩
  have c : Continuous (fun s : ℝ => x-s • b i) := by fun_prop
  have e : ∀ᶠ s : ℝ in 𝓝 0, x-s • b i ∈ ball x ε := (c.tendsto 0)
    (by simpa using isOpen_ball.mem_nhds (mem_ball_self he : x ∈ ball x ε))
  obtain ⟨s,hs,spos⟩ := ((e.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin)).exists
  have below : p (x-s • b i) < p x := by rw [map_sub,map_smul]; exact sub_lt_self _ (mul_pos spos (hb i).2)
  obtain ⟨z,⟨ze,low⟩,zd⟩ := hd.inter_open_nonempty (ball x ε ∩ {z | p z < p x})
    (isOpen_ball.inter (isOpen_lt p.continuous continuous_const)) ⟨_,hs,below⟩
  refine ⟨z,zd,b,fun j => (hb j).1,t z,fun j => div_pos (sub_pos.mpr low) (hb j).2,?_⟩
  intro j
  let y := z+t z j • b j
  have mem : y-x ∈ V := by
    rw [← ker,LinearMap.mem_ker]
    change p (z+t z j • b j-x)=0
    rw [map_sub,map_add,map_smul]
    change p z+(p x-p z)/p (b j)*p (b j)-p x=0
    rw [div_mul_cancel₀ _ (hb j).2.ne']
    ring
  refine ⟨⟨y-x,mem⟩,?_,by change y=x+(y-x); abel⟩
  simpa only [mem_ball,dist_zero_right,Submodule.coe_norm,dist_eq_norm,sub_zero] using good ze j

end AFEquality.Separator
