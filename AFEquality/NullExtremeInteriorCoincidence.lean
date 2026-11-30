/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.AlignedRulings
import AFEquality.NullExtremeInteriorChordBox

/-! A plane containing the partner's direction along an original chord
forces coincidence with the third entry, by the aligned-rulings theorem. -/

noncomputable section
namespace AFEquality.NullExtremeInterior
open Set Metric Filter Module Parabolic RuledQuadric
open scoped Topology

theorem ChordPatch.point_on_chord {Ω f} (P : ChordPatch Ω f) {y : Space 2}
    (base : atHeight y 0 ∈ P.O) {z : Space 3} (hit : z ∈ gapRuling Ω f (atHeight y 0)) :
    chartPoint P.w y (z 2)=z := by
  have mem := AffineSubspace.mem_mk'.mp hit
  rw [P.line _ base] at mem
  obtain ⟨s,eq⟩ := Submodule.mem_span_singleton.mp mem
  have eq' : s • atHeight (P.w y) 1=z-atHeight y 0 := eq
  have high := congrArg (fun v : Space 3 => v 2) eq'
  have ht : s=z 2 := by simpa using high
  rw [←ht,chartPoint_eq_line,eq']
  abel

theorem coincidence_of_partner_plane {Ω F a R} (S : GapNullBall Ω F a R) (σ : Equiv.Perm (Fin 3))
    (P : ChordPatch Ω (F (σ 0))) (Q : ChordPatch Ω (F (σ 1))) {y : Space 2}
    (base : atHeight y 0 ∈ P.O) (physical : atHeight y 0 ∈ ball a R)
    (ex : extremeOn Ω F (atHeight y 0))
    (distinct : gapFlatSpace Ω (F (σ 0)) (atHeight y 0) ≠ gapFlatSpace Ω (F (σ 1)) (atHeight y 0))
    {b : ℝ} (bp : 0<b) (hit : ∀ s∈Ioo (-b) b, chartPoint P.w y s∈Q.O)
    (H : Submodule ℝ (Space 3)) (rank : finrank ℝ H=2)
    (axis : atHeight (P.w y) 1∈H)
    (partner : ∀ s∈Ioo (-b) b, atHeight (Q.slope (chartPoint P.w y s)) 1∈H) :
    gapFlatSpace Ω (F (σ 0)) (atHeight y 0) = gapFlatSpace Ω (F (σ 2)) (atHeight y 0) := by
  have zero : (atHeight y 0) 2 ∈ Ioo (-b) b := by simpa using And.intro (neg_lt_zero.mpr bp) bp
  have op : IsOpen ((fun x : Space 3 => x 2) ⁻¹' Ioo (-b) b) :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp op _ zero
  apply S.aligned_rulings_force_coincidence physical ex σ H rank _ distinct ⟨r,hr,?_⟩
  · rw [P.line _ base]
    exact (Submodule.span_singleton_le_iff_mem ..).mpr axis
  · intro z hz onLine
    have hs := sub hz
    have eq := P.point_on_chord base onLine
    rw [←eq,Q.line _ (hit _ hs)]
    exact (Submodule.span_singleton_le_iff_mem ..).mpr (partner _ hs)

end AFEquality.NullExtremeInterior
