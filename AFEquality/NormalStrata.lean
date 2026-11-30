/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.IndependentRepresentatives
import AFEquality.BallDirections

/-! Compact strata of feet carrying a quantitatively independent finite
family of common exterior normals. A whole exposed face belongs to one stratum. -/
noncomputable section
namespace AFEquality
open Set
open scoped RealInnerProductSpace
variable {n r : ℕ}

def normalStratum (K : Body n) (r j : ℕ) : Set (Space n) :=
  {x | x ∈ K ∧ ∃ w : Fin r → Space n,
    (∀ i, ‖w i‖ ≤ j+1) ∧ (∀ i, x ∈ exposedFace K (w i)) ∧
    ∀ a : Fin r → ℝ, ∀ i, |a i| ≤ (j+1) * ‖∑ i, a i • w i‖}

set_option maxHeartbeats 900000 in
theorem isCompact_normalStratum (K : Body n) (r j : ℕ) : IsCompact (normalStratum K r j) := by
  let B : Set (Fin r → Space n) := univ.pi fun _ => Metric.closedBall 0 (j+1)
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  let P := Space n × (Fin r → Space n)
  let G : Set P := ((K : Set _) ×ˢ B) ∩
    ((⋂ i, {p | ⟪p.2 i,p.1⟫ = h K (p.2 i)}) ∩
      ⋂ (a : Fin r → ℝ) (i : Fin r), {p | |a i| ≤ (j+1) * ‖∑ l, a l • p.2 l‖})
  have hw (i : Fin r) : Continuous (fun p : P => p.2 i) := (continuous_apply i).comp continuous_snd
  have hi (i : Fin r) : IsClosed {p : P | ⟪p.2 i,p.1⟫ = h K (p.2 i)} :=
    isClosed_eq ((hw i).inner continuous_fst) ((continuous_h K).comp (hw i))
  have hs (a : Fin r → ℝ) : Continuous (fun p : P => ∑ l, a l • p.2 l) :=
    continuous_finsetSum _ fun l _ => (hw l).const_smul (a l)
  have hl (a : Fin r → ℝ) (i : Fin r) : IsClosed {p : P | |a i| ≤ (j+1) * ‖∑ l, a l • p.2 l‖} :=
    isClosed_le continuous_const (continuous_const.mul (hs a).norm)
  have hG : IsCompact G := (K.isCompact.prod hB).inter_right
    ((isClosed_iInter hi).inter (isClosed_iInter fun a => isClosed_iInter (hl a)))
  have he : normalStratum K r j = Prod.fst '' G := by
    ext x
    constructor
    · rintro ⟨hx,w,hw,hm,hlo⟩
      refine ⟨(x,w),⟨⟨hx,fun i _ => mem_closedBall_zero_iff.mpr (hw i)⟩,?_,?_⟩,rfl⟩
      · exact mem_iInter.mpr fun i => (hm i).2
      · exact mem_iInter.mpr fun a => mem_iInter.mpr fun i => hlo a i
    · rintro ⟨⟨x,w⟩,hg,rfl⟩
      exact ⟨hg.1.1,w,fun i => mem_closedBall_zero_iff.mp (hg.1.2 i (mem_univ _)),
        fun i => ⟨hg.1.1,mem_iInter.mp hg.2.1 i⟩,
        fun a i => mem_iInter.mp (mem_iInter.mp hg.2.2 a) i⟩
  exact he ▸ hG.image continuous_fst

theorem exposedFace_subset_normalStratum (K : Body n) (u : Space n) (r : ℕ)
    (rank : r ≤ Module.finrank ℝ (Submodule.span ℝ (faceNormalCone K u))) :
    ∃ j : ℕ, exposedFace K u ⊆ normalStratum K r j := by
  classical
  let A := faceNormalCone K u
  obtain ⟨w,hw,ind⟩ := exists_independent_representatives (fun _ : Fin r => A) (by
    intro I
    rcases I.eq_empty_or_nonempty with rfl | hi
    · simp
    · rw [Finset.sup_const hi]
      exact (by simpa using I.card_le_univ : I.card ≤ r).trans rank)
  let F := Fintype.linearCombination ℝ w
  obtain ⟨c,_,hc⟩ := F.injective_iff_antilipschitz.mp ind.fintypeLinearCombination_injective
  obtain ⟨j,hj⟩ := exists_nat_gt ((c:ℝ) + ∑ i, ‖w i‖)
  have hsum : 0 ≤ ∑ i, ‖w i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hcj : (c:ℝ) ≤ j+1 := by linarith
  refine ⟨j,fun x hx => ⟨hx.1,w,?_,fun i => hw i hx,?_⟩⟩
  · intro i
    have hs := Finset.single_le_sum (f := fun i => ‖w i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    linarith [c.coe_nonneg]
  · intro a i
    have h := ZeroHomClass.bound_of_antilipschitz F hc a
    simpa only [Real.norm_eq_abs,F,Fintype.linearCombination_apply] using
      (norm_le_pi_norm a i).trans (h.trans (mul_le_mul_of_nonneg_right hcj (norm_nonneg (F a))))

end AFEquality
