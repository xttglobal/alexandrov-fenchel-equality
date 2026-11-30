/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SegmentMeasure
import AFEquality.Sufficiency

/-! Support transfer from a coordinate projection to a ball reference. -/

noncomputable section

namespace AFEquality.Extrusion

open Set MeasureTheory
open scoped NNReal

variable {n : ℕ} {C : Fin n → Body (n+2)}

/-- The support of the projected mixed area measure embeds in the support with a ball
reference. Both are characterized solely by the defining integrals. -/
theorem equatorial_support_lift (i : Fin (n+2))
    (μ : Body (n+2) → Measure (Sphere (n+2)))
    (area : ∀ P, IsMixedAreaMeasure (Fin.cons P C) (μ P))
    {ν : Measure (Sphere (n+1))} (hν : IsMixedAreaMeasure (project i ∘ C) ν) :
    equator i '' ν.support ⊆ (μ (ballBody _)).support := by
  rintro _ ⟨u,hu,rfl⟩
  apply area_support_subset_ball μ area (axisSegment i 1)
  rw [(area (axisSegment i 1)).unique (areaMeasure_axisSegment i 1 C hν),
    Measure.support_eq_forall_isOpen]
  intro U huU hU
  rw [Measure.coe_nnreal_smul_apply, Measure.map_apply (continuous_equator i).measurable
    hU.measurableSet]
  apply ENNReal.mul_pos_iff.mpr
  constructor
  · exact_mod_cast (show 0 < 1 / (n+1 : ℝ≥0) by positivity)
  · exact (Measure.mem_support_iff_forall u).mp hu _
      ((hU.preimage (continuous_equator i)).mem_nhds huU)

/-- In dimension five, Schneider's identity in dimension four suffices to lift
every extreme direction of a coordinate projection. -/
theorem equatorial_extreme_four_to_five (lower : SchneiderFour) (i : Fin 5)
    (C : Fin 3 → Body 5) (μ : Body 5 → Measure (Sphere 5))
    (area : ∀ P, IsMixedAreaMeasure (Fin.cons P C) (μ P)) :
    equator i '' closure (extremeDirections (project i ∘ C)) ⊆ (μ (ballBody 5)).support := by
  obtain ⟨ν,hν,idν⟩ := lower (project i ∘ C)
  rw [← idν]
  exact equatorial_support_lift i μ area hν

end AFEquality.Extrusion
