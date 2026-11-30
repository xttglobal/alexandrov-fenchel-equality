/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RawNoGapPatchDense

/-! Choice of an extreme center with short returns in every orientation
and at every scale, locally uniformly at each fixed scale. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module Filter RuledQuadric
open scoped Topology

def rawShortReturnsAt (Ω : Set (Space 3)) (F : Fin 3 → Space 3 → ℝ) (x : Space 3) : Prop :=
  ∀ ℓ : ℝ, 0<ℓ → ∃ c : ℝ, 0<c ∧ ∀ y∈ball x c, extremeOn Ω F y →
    ∀ (j : Fin 3) (d : Sphere 3), d.val∈gapFlatSpace Ω (F j) y → ∃ t∈Ioo 0 ℓ, extremeOn Ω F (y+t • d.val)

/-- Selection of a center of short returns, simultaneously at a countable family of
arbitrarily small scales. There is an extreme with the required
locally uniform returns in every prescribed ball centered at an extreme. -/
theorem GapNullBall.select_short_return_center {Ω F b R} (S : GapNullBall Ω F b R)
    (base : extremeOn Ω F b) {c : ℝ} (cp : 0<c) (room : 2*c≤R)
    (perfect : ∀ j x, x∈ball b c → extremeOn Ω F x →
      x∈closure (({z | extremeOn Ω F z} ∩ (gapRuling Ω (F j) x : Set (Space 3))) \ {x})) :
    ∃ x∈ball b c, extremeOn Ω F x ∧ rawShortReturnsAt Ω F x := by
  let X := rawExtremeWindow Ω F b c
  let ℓ (n : ℕ) : ℝ := c/(n+1)
  let O (p : Fin 3 × ℕ) : Set X := (rawGapStarts Ω F p.1 (ℓ p.2))ᶜ
  have len (n) : 0<ℓ n := div_pos cp (by positivity)
  have lc (n) : ℓ n≤c := div_le_self cp.le (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have openO (p) : IsOpen (O p) := (S.closed_raw_gap_starts (len p.2) (by linarith [lc p.2]) p.1).isOpen_compl
  have denseO (p) : Dense (O p) := S.dense_short_returns (len p.2) (by linarith [lc p.2]) p.1 (perfect p.1)
  letI : BaireSpace X := (S.isGδ_extreme_window isOpen_ball (ball_subset_ball (by linarith : c≤R))).baireSpace_of_t2Space_locallyCompactSpace
  letI : Nonempty X := ⟨⟨b,base,mem_ball_self cp⟩⟩
  obtain ⟨x,good⟩ := (dense_iInter_of_isOpen openO denseO).nonempty
  have all (p) : x∈O p := mem_iInter.mp good p
  refine ⟨x.val,x.property.2,x.property.1,?_⟩
  intro h hp
  obtain ⟨n,nb⟩ := exists_nat_gt (c/h)
  have small : ℓ n<h := (div_lt_iff₀ (by positivity)).mpr (by nlinarith [(div_lt_iff₀ hp).mp nb])
  have common : ∀ᶠ z in 𝓝 x, ∀ j : Fin 3, z∈O (j,n) := Filter.eventually_all.mpr
    (fun j => (openO _).mem_nhds (all (j,n)))
  obtain ⟨d,dp,near⟩ := Metric.mem_nhds_iff.mp common
  obtain ⟨a,ap,domain⟩ := Metric.isOpen_iff.mp isOpen_ball x.val x.property.2
  refine ⟨min a d,lt_min ap dp,?_⟩
  intro y yi ex j v mem
  let z : X := ⟨y,ex,domain ((ball_subset_ball (min_le_left a d)) yi)⟩
  have zi : z∈ball x d := (ball_subset_ball (min_le_right a d)) yi
  have ok := near zi j
  by_contra! missing
  exact ok ⟨v,mem,fun t ht => missing t ⟨ht.1,ht.2.trans small⟩⟩

end AFEquality.Parabolic
