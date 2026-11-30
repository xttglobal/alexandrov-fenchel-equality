/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NestedDeletionPath
import AFEquality.FrozenApproximation
import AFEquality.TransportNormalization

/-! Choice of a fine path after the gap of the coarse tuple is known. -/

noncomputable section
namespace AFEquality.FacetMatrix
open Set Filter Metric
open scoped Topology NNReal
variable {m : ℕ}

/-- A single common frame for the entire path and its three test bodies. -/
structure TransportFrame (P Q : Fin (m+1) → Body (m+3)) (S X Y : Body (m+3)) where
  ι : Type
  [ft : Fintype ι]
  [de : DecidableEq ι]
  A : SimpleFacetChart (m+3) ι
  path : Relation.ReflTransGen A.IsVertexDeletion P Q
  coarse : faceRefines A.body S
  left : faceRefines A.body X
  right : faceRefines A.body Y
  source : ∀ i, faceRefines A.body (P i)
  target : ∀ i, faceRefines A.body (Q i)

attribute [instance] TransportFrame.ft TransportFrame.de

private theorem exists_transport_frame (P Q : Fin (m+1) → Body (m+3))
    (pP : ∀ j, IsPolytope (P j)) (pQ : ∀ j, IsPolytope (Q j))
    (sub : ∀ j, (Q j : Set (Space (m+3))) ⊆ P j) (crit : CriticalCollection Q)
    (S X Y : Body (m+3)) (pS : IsPolytope S) (pX : IsPolytope X) (pY : IsPolytope Y)
    (t : ℝ) (ht : 0 < t) : ∃ F : TransportFrame P Q S X Y,
      ∀ u : Sphere (m+3), 1 ≤ h F.A.body u.val ∧ h F.A.body u.val ≤ 1+t := by
  let tests : Fin 3 → Body (m+3) := ![S,X,Y]
  have poly j : IsPolytope (tests j) := by fin_cases j <;> assumption
  obtain ⟨ι,ft,de,A,path,ref,r,shell⟩ := exists_nested_vertex_deletion_path P Q pP pQ sub crit tests poly ht
  exact ⟨⟨ι,A,path,ref 0,ref 1,ref 2,fun i => (r i).1,fun i => (r i).2⟩,shell⟩

/-- At fixed coarse stage, the fine index and a near-spherical frame can
be chosen to control the scaled action, the center, and the uniform test
error simultaneously. The scale can be arbitrarily large. -/
theorem select_transport_frame (C : Fin (m+1) → Body (m+3)) (Y : ℕ → Fin (m+1) → Body (m+3))
    (K L : Body (m+3)) (X Z : ℕ → Body (m+3))
    (pY : ∀ i j, IsPolytope (Y i j)) (pX : ∀ i, IsPolytope (X i)) (pZ : ∀ i, IsPolytope (Z i))
    (nest : ∀ i l, i ≤ l → ∀ j, (Y i j : Set (Space (m+3))) ⊆ Y l j)
    (yl : Tendsto Y atTop (𝓝 C)) (xl : Tendsto X atTop (𝓝 K)) (zl : Tendsto Z atTop (𝓝 L))
    (pos : 0 < afVolume (ballBody _) (ballBody _) C)
    (null : (mixedAreaMeasure (Fin.cons K C)).toMeasure = (mixedAreaMeasure (Fin.cons L C)).toMeasure)
    (i : ℕ) (crit : CriticalCollection (Y i)) (S : Body (m+3)) (pS : IsPolytope S)
    (c ε : ℝ) (ep : 0 < ε) : ∃ j ≥ i, ∃ F : TransportFrame (Y j) (Y i) S (X j) (Z j),
      let R := F.A.body
      let a := transportCenter (X j) (Z j) R (Y j)
      (∀ u : Sphere (m+3), 1 ≤ h R u.val ∧ h R u.val ≤ 1+ε) ∧ dist R (ballBody _) ≤ ε ∧
      |a| ≤ ε ∧ dist (transportTest (X j) (Z j) R a) (sphereSupport K-sphereSupport L) ≤ ε ∧
      c*transportEnergy (X j) (Z j) R (Y j) a ≤ ε := by
  let j (l : ℕ) := max l i
  let t (l : ℕ) : ℝ := 1/(l+1:ℝ)
  have tp l : 0 < t l := by dsimp [t]; positivity
  choose F shell using fun l : ℕ => exists_transport_frame (Y (j l)) (Y i) (pY _) (pY _)
    (nest i _ (le_max_right ..)) crit S (X (j l)) (Z (j l)) pS (pX _) (pZ _) (t l) (tp l)
  let R (l : ℕ) := (F l).A.body
  have bound l : dist (R l) (ballBody _) ≤ t l := (shell_norm_and_distance (R l) (tp l).le (shell l)).2
  have tl : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have rl : Tendsto R atTop (𝓝 (ballBody _)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) bound tl)
  have jl : Tendsto j atTop atTop := tendsto_atTop_mono (fun l => le_max_left l i) tendsto_id
  obtain ⟨al,fl,el⟩ := transport_null_limits (xl.comp jl) (zl.comp jl) rl (yl.comp jl) pos null
  have absA := al.norm
  rw [norm_zero] at absA
  have smallE := (tendsto_const_nhds (x:=c)).mul el
  rw [mul_zero] at smallE
  obtain ⟨l,atL,aa,ff,ee⟩ := ((tl.eventually_lt_const ep).and
    ((absA.eventually_lt_const ep).and (((tendsto_iff_dist_tendsto_zero.mp fl).eventually_lt_const ep).and
    (smallE.eventually_lt_const ep)))).exists
  exact ⟨j l,le_max_right ..,F l,fun u => ⟨(shell l u).1,((shell l u).2).trans (by linarith)⟩,
    (bound l).trans atL.le,aa.le,ff.le,ee.le⟩

end AFEquality.FacetMatrix
