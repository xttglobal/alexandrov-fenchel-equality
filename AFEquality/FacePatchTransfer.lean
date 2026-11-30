/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FacePatchStability
import Mathlib.Topology.UrysohnsLemma

/-! Transfer of local area estimates from polytopes to arbitrary bodies using
weak continuity and stability of the exposed-face graph. -/
noncomputable section
namespace AFEquality
open Set MeasureTheory
variable {n : ℕ}

theorem facePatch_bound_of_dense_polytopes (ν : Body n → FiniteMeasure (Sphere n))
    (cont : Continuous ν) {P : Set (Space n)} (hP : IsOpen P) {M : ℝ} (hM : 0 ≤ M)
    (poly : ∀ L : Body n, IsPolytope L → (ν L : Measure _).real (facePatch L P) ≤ M)
    (K : Body n) : (ν K : Measure _).real (facePatch K P) ≤ M := by
  by_contra! bad
  have bad' : ENNReal.ofReal M < (ν K : Measure _) (facePatch K P) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact (ENNReal.ofReal_lt_ofReal_iff (hM.trans_lt bad)).mpr bad
  obtain ⟨H,hsub,hH,hgt⟩ := (isOpen_facePatch K hP).measurableSet.exists_lt_isCompact_of_ne_top
    (measure_ne_top _ _) bad'
  obtain ⟨V,W,hV,hW,hK,hHW,hface⟩ := exists_uniform_face_patch K hP hH hsub
  obtain ⟨f,h₀,h₁,hf⟩ := exists_continuous_zero_one_of_isClosed hW.isClosed_compl hH.isClosed
    (Set.disjoint_left.mpr fun x hx hxin => hx (hHW hxin))
  let g := fun L : Body n => ∫ u, f u ∂(ν L)
  have hg : Continuous g := (FiniteMeasure.continuous_integral_continuousMap f).comp cont
  have hi (L : Body n) : Integrable f (ν L : Measure _) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hupper : ∀ L ∈ {P : Body n | IsPolytope P} ∩ V, g L ≤ M := by
    intro L hL
    have hle : g L ≤ (ν L : Measure _).real W := by
      rw [← integral_indicator_one hW.measurableSet]
      apply integral_mono (hi L) ((integrable_const (1 : ℝ)).indicator hW.measurableSet)
      intro x
      by_cases hx : x ∈ W
      · simpa [hx] using (hf x).2
      · simp [hx,h₀ (show x ∈ Wᶜ from hx)]
    exact hle.trans ((measureReal_mono (hface L hL.2)).trans (poly L hL.1))
  have hlim : g K ≤ M := (closure_minimal hupper (isClosed_le hg continuous_const))
    (by simpa only [inter_comm] using (dense_polytopes n).open_subset_closure_inter hV hK)
  have hlo : (ν K : Measure _).real H ≤ g K := by
    rw [← integral_indicator_one hH.measurableSet]
    apply integral_mono ((integrable_const (1 : ℝ)).indicator hH.measurableSet) (hi K)
    intro x
    by_cases hx : x ∈ H
    · simp [hx,h₁ hx]
    · simpa [hx] using (hf x).1
  have hlt := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr hgt
  rw [ENNReal.toReal_ofReal hM] at hlt
  exact (hlo.trans hlim).not_gt hlt

end AFEquality
