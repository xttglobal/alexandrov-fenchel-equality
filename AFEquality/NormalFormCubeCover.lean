/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.KuhnParity
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! The lower-dimensional obstruction in the segment lemma.
A finite closed cover of the cube in which no member meets opposite
faces has a point belonging to at least n+1 different members. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Filter Cubical Metric
open scoped Topology

theorem cube_cover_multiplicity {n : ℕ} {I : Type*} [Finite I]
    (C : I → Set (Fin n → ℝ)) (closed : ∀ i, IsClosed (C i))
    (cover : ∀ x ∈ cube (Fin n), ∃ i, x ∈ C i)
    (opposite : ∀ i j, ∀ x ∈ C i, ∀ y ∈ C i, x j= -1 → y j≠1) :
    ∃ x ∈ cube (Fin n), ∃ slots : Fin (n+1) ↪ I, ∀ k, x ∈ C (slots k) := by
  classical
  letI : Nonempty I := by
    obtain ⟨i,_⟩ := cover 0 (mem_cube.mpr (fun _ => by constructor <;> norm_num))
    exact ⟨i⟩
  let pick (x : Fin n → ℝ) := if h : x ∈ cube (Fin n) then (cover x h).choose else Classical.arbitrary I
  have picked {x} (hx : x ∈ cube (Fin n)) : x ∈ C (pick x) := by simpa [pick,hx] using (cover x hx).choose_spec
  let faces (i : I) (j : Fin n) := decide (∃ y ∈ C i, y j=1)
  let color (i : I) := label (faces i)
  let labelGrid (m : ℕ) (v : Fin n → ℕ) := color (pick (embed (m+1) v))
  have low (m v) (grid : ∀ j, v j≤m+1) (j : Fin n) (eq : v j=0) : labelGrid m v ≠ j.castSucc := by
    intro bad
    have h := label_castSucc (show label (faces (pick (embed (m+1) v)))=j.castSucc from bad)
    obtain ⟨y,hy,hj⟩ := of_decide_eq_true h
    exact opposite _ j _ (picked (embed_mem (Nat.succ_pos m) grid)) y hy (by simp [embed,eq]) hj
  have high (m v) (grid : ∀ j, v j≤m+1) (j : Fin n) (eq : v j=m+1) : labelGrid m v≤j.castSucc := by
    apply label_le
    apply decide_eq_true
    refine ⟨_,picked (embed_mem (Nat.succ_pos m) grid),?_⟩
    rw [embed_apply,eq]
    push_cast
    field_simp
    ring
  choose b π bounds walk using fun m => kuhnSperner n (m+1) (Nat.succ_pos m) (labelGrid m) (low m) (high m)
  choose j labels using walk
  let z (m : ℕ) := embed (m+1) (b m)
  have compact : IsCompact (cube (Fin n)) := by rw [cube,← pi_univ_Icc]; exact isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨x,inside,k,mk,lim⟩ := compact.tendsto_subseq
    (fun m => (show z m ∈ cube (Fin n) from embed_mem (Nat.succ_pos m) (fun i => by have := bounds m i; omega)))
  let v (m : ℕ) (l : Fin (n+1)) := kuhnVertex (b m) (π m) (j m l)
  have nearby (l : Fin (n+1)) : Tendsto (fun m => embed (k m+1) (v (k m) l)) atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have mesh : Tendsto (fun m => (2:ℝ)/((k m : ℝ)+1)) atTop (𝓝 0) :=
      Tendsto.const_div_atTop (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp mk.tendsto_atTop)) 2
    have delta : Tendsto (fun m => embed (k m+1) (v (k m) l) i-z (k m) i) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      apply squeeze_zero (fun _ => abs_nonneg _) _ mesh
      intro m
      dsimp [v,z]
      rw [kuhnVertex_eq_corner]
      simpa only [Nat.cast_add,Nat.cast_one] using embed_corner_dist (N:=k m+1) (b (k m)) _ i
    simpa using delta.add ((tendsto_pi_nhds.mp lim) i)
  let K (l : Fin (n+1)) := ⋃ i : {i : I // color i=l}, C i.val
  have closedK (l) : IsClosed (K l) := isClosed_iUnion_of_finite (fun i => closed i.val)
  have each (l : Fin (n+1)) : x ∈ K l := by
    apply (closedK l).mem_of_tendsto (nearby l)
    filter_upwards with m
    let w := v (k m) l
    have inCube : embed (k m+1) w ∈ cube (Fin n) := by
      apply embed_mem (Nat.succ_pos _)
      intro i
      dsimp [w,v]
      rw [kuhnVertex_eq_corner]
      exact corner_le (bounds _) _ i
    exact mem_iUnion.mpr ⟨⟨pick _,labels (k m) l⟩,picked inCube⟩
  choose P mem using fun l => mem_iUnion.mp (each l)
  exact ⟨x,inside,⟨fun l => (P l).val,fun l m eq => (P l).property.symm.trans ((congrArg color eq).trans (P m).property)⟩,mem⟩

end AFEquality.RuledQuadric
