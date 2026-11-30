/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SheetNormalizedPotential
import AFEquality.RuledWallGeometry
import AFEquality.ChartBlaschkeLimit

/-! The odd entry collapses to a strictly bent axial trace. The double
entry retains its normalized unit bend on the middle line of the limit. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology

private theorem tendsto_xyz_of_coords {T : Type*} {l : Filter T} {a b c : T → ℝ} {A B C : ℝ}
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) (hc : Tendsto c l (𝓝 C)) :
    Tendsto (fun j => xyz (a j) (b j) (c j)) l (𝓝 (xyz A B C)) := by
  unfold xyz
  exact ((ha.smul tendsto_const_nhds).add (hb.smul tendsto_const_nhds)).add (hc.smul tendsto_const_nhds)

/-- Pullback under a degenerating sheet dilation converges locally uniformly
to restriction to the corresponding graph ruling. -/
theorem locallyUniform_sheetDilation {Ω V : Set (Space 3)} (op : IsOpen Ω) (ov : IsOpen V)
    {f : Space 3 → ℝ} (cf : ContinuousOn f Ω) (c δ : ℕ → ℝ) {v : ℝ}
    (ct : Tendsto c atTop (𝓝 v)) (dt : Tendsto δ atTop (𝓝 0))
    (inside : ∀ x∈V, gridPoint (x 0) v∈Ω) :
    TendstoLocallyUniformlyOn (fun n x => f (sheetDilation (c n) (δ n) x))
      (fun x => f (gridPoint (x 0) v)) atTop V := by
  apply ov.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro x hx
  let L := atTop (α:=ℕ) ×ˢ 𝓝 x
  have a : Tendsto (fun y : ℕ × Space 3 => c y.1) L (𝓝 v) := ct.comp tendsto_fst
  have b : Tendsto (fun y : ℕ × Space 3 => δ y.1) L (𝓝 0) := dt.comp tendsto_fst
  have coordinates (j : Fin 3) : Tendsto (fun y : ℕ × Space 3 => y.2 j) L (𝓝 (x j)) :=
    ((PiLp.continuous_apply 2 _ j).tendsto x).comp tendsto_snd
  have pull : Tendsto (fun y : ℕ × Space 3 => sheetDilation (c y.1) (δ y.1) y.2) L (𝓝 (gridPoint (x 0) v)) := by
    have cy : Tendsto (fun y : ℕ×Space 3 => c y.1+δ y.1*y.2 1) L (𝓝 v) := by simpa using a.add (b.mul (coordinates 1))
    have cz : Tendsto (fun y : ℕ×Space 3 => c y.1*y.2 0+δ y.1*y.2 2) L (𝓝 (x 0*v)) := by
      simpa [mul_comm v (x 0)] using (a.mul (coordinates 0)).add (b.mul (coordinates 2))
    exact tendsto_xyz_of_coords (coordinates 0) cy cz
  have cg : Continuous (fun x : Space 3 => gridPoint (x 0) v) := by unfold gridPoint xyz; fun_prop
  have row : Tendsto (fun y : ℕ × Space 3 => gridPoint (y.2 0) v) L (𝓝 (gridPoint (x 0) v)) :=
    (cg.tendsto x).comp tendsto_snd
  have fc := (cf.continuousAt (op.mem_nhds (inside x hx))).tendsto
  exact ((fc.comp row).prodMk_nhds (fc.comp pull)).mono_right (nhds_le_uniformity _)

/-- The odd normal-form direction restriction gives strict bend at every
prescribed symmetric axial scale, at the ruling chosen in the limit. -/
theorem RuledPiece.odd_strict_bend {Ω P : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ}
    (piece : RuledPiece Ω P F) (op : IsOpen Ω) (cv : ConvexOn ℝ Ω (F 0))
    {s t r : ℝ} (hr : 0<r) (mid : gridPoint s t∈P)
    (left : gridPoint (s-r) t∈Ω) (right : gridPoint (s+r) t∈Ω) :
    2*F 0 (gridPoint s t) < F 0 (gridPoint (s-r) t)+F 0 (gridPoint (s+r) t) := by
  let v := Parabolic.ruling t
  have shift (a : ℝ) : gridPoint s t+a • v=gridPoint (s+a) t := by
    ext j
    fin_cases j <;> simp [gridPoint,v,Parabolic.ruling,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;> ring
  have minus : gridPoint s t-r • v=gridPoint (s-r) t := by simpa [sub_eq_add_neg] using shift (-r)
  obtain ⟨p,hp⟩ := subgradOn_nonempty op cv (piece.inside mid)
  have fr := hp _ right
  have fl := hp _ left
  rw [← shift r,add_sub_cancel_left,map_smul,smul_eq_mul] at fr
  rw [← minus,sub_sub_cancel_left] at fl
  by_contra! eq
  have equal : F 0 (gridPoint s t+r • v)+F 0 (gridPoint s t-r • v)=2*F 0 (gridPoint s t) := by
    rw [map_neg,map_smul,smul_eq_mul] at fl
    rw [shift] at fr
    rw [minus] at fl
    rw [shift,minus]
    linarith
  have bad := (piece.ruling 0 _ mid v).mp ⟨r,hr,(shift r).symm ▸ right,minus.symm ▸ left,equal⟩
  change v 0=0 ∧ _ at bad
  simpa [v,Parabolic.ruling] using bad.1

/-- The unit bend survives any locally uniform limit that contains all
three marked grid points, regardless of the chosen subsequence. -/
theorem unit_bend_in_limit {K : Set (Space 3)} (f : ℕ → Space 3 → ℝ) (G : Space 3 → ℝ)
    (lim : TendstoUniformlyOn f G atTop K) (points : ∀ y∈({-1,0,1}:Set ℝ), gridPoint 0 y∈K)
    (norm : ∀ n, f n (gridPoint 0 1)+f n (gridPoint 0 (-1))-2*f n (gridPoint 0 0)=1) :
    G (gridPoint 0 1)+G (gridPoint 0 (-1))-2*G (gridPoint 0 0)=1 := by
  have conv := ((lim.tendsto_at (points 1 (by simp))).add (lim.tendsto_at (points (-1) (by simp)))).sub
    ((tendsto_const_nhds (x:=(2:ℝ))).mul (lim.tendsto_at (points 0 (by simp))))
  apply tendsto_nhds_unique conv
  exact tendsto_const_nhds.congr (fun n => (norm n).symm)

end AFEquality.Parabolic
