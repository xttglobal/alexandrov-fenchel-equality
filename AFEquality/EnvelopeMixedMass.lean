/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.LocalMixedMeasure
import AFEquality.EnvelopeGluing
import AFEquality.EnvelopeContacts

/-! Vanishing of the mixed mass persists on every subregion after patching
the boundary envelopes. -/

noncomputable section
namespace AFEquality
open Set Metric MeasureTheory
open scoped Classical

theorem mixedMass_nonneg_and_mono {m : ℕ} {Ω D V : Set (Space (m+1))} (ho : IsOpen Ω)
    (hd : IsOpen D) (hdn : D.Nonempty) (hc : IsCompact (closure D)) (sΩ : closure D ⊆ Ω)
    (hv : IsOpen V) (sub : V ⊆ D) (F : Fin (m+1) → Space (m+1) → ℝ)
    (hf : ∀ j, ConvexOn ℝ Ω (F j)) :
    0 ≤ mixedMongeAmpereMass Ω V F ∧ mixedMongeAmpereMass Ω V F ≤ mixedMongeAmpereMass Ω D F := by
  obtain ⟨K,hK,inside,sK⟩ := exists_compact_between hc ho sΩ
  have dK := subset_closure.trans inside
  have ne : K.Nonempty := hdn.mono (dK.trans interior_subset)
  obtain ⟨B,_,formula⟩ := local_mixedMass_representation 0 ho hK sK ne F hf
  rw [formula V (sub.trans dK) hv,formula D dK hd]
  exact ⟨ENNReal.toReal_nonneg,measureReal_mono (image_mono sub)⟩

/-- On every open subregion of the original zero-mass ball the patched
tuple still has zero mixed Monge–Ampère mass. -/
theorem mixedMass_patch_zero {m : ℕ} {Ω D : Set (Space (m+1))} (ho : IsOpen Ω)
    (hd : IsOpen D) (cv : Convex ℝ D) (hc : IsCompact (closure D)) (sΩ : closure D ⊆ Ω)
    {c : Space (m+1)} {r : ℝ} (hr : 0 < r) (sD : closedBall c r ⊆ D)
    (F : Fin (m+1) → Space (m+1) → ℝ) (hf : ∀ j, ConvexOn ℝ Ω (F j))
    (hz : mixedMongeAmpereMass Ω D F = 0) :
    let G (j : Fin (m+1)) := (closedBall c r).piecewise (boundaryEnvelope (Metric.sphere c r) (F j)) (F j)
    ∀ V ⊆ D, IsOpen V → mixedMongeAmpereMass Ω V G = 0 := by
  classical
  intro G V sub hv
  have hG (j) : ConvexOn ℝ Ω (G j) :=
    convexOn_patched_boundaryEnvelope ho (hf j) c hr (sD.trans (subset_closure.trans sΩ))
  have agree (j) : EqOn (F j) (G j) (Ω \ closedBall c r) := fun y hy =>
    (piecewise_eq_of_notMem _ _ _ hy.2).symm
  have zero := (mixedMongeAmpereMass_eq_of_compact_change ho (hf 0).1 hd cv hc sΩ
    (isCompact_closedBall c r) sD F G hf hG agree).symm.trans hz
  have pair := mixedMass_nonneg_and_mono ho hd ⟨c,sD (mem_closedBall_self hr.le)⟩ hc sΩ hv sub G hG
  exact pair.2.trans_eq zero |>.antisymm pair.1

end AFEquality
