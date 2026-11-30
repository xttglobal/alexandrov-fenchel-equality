/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Approximation

noncomputable section
namespace AFEquality
open Set MeasureTheory
open scoped NNReal
variable {m : ℕ}

/-- The mixed area integral determines a jointly weakly continuous family of finite measures.
The body tuple carries the product Hausdorff topology. -/
theorem continuous_mixedArea_family (μ : (Fin m → Body (m+1)) → FiniteMeasure (Sphere (m+1)))
    (area : ∀ C, IsMixedAreaMeasure C (μ C)) : Continuous μ := by
  apply continuous_iff_isClosed.mpr
  intro F hF
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro C hC
  let R : ℝ≥0 := ⟨|areaValue (ballBody _) C|+1, by positivity⟩
  let U := {D : Fin m → Body (m+1) | areaValue (ballBody _) D < R}
  let H := {D : Fin m → Body (m+1) | ∃ ν : FiniteMeasure (Sphere (m+1)),
    ν.mass ≤ R ∧ ν ∈ F ∧ IsMixedAreaMeasure D ν}
  have openU : IsOpen U := isOpen_lt (continuous_areaValue _) continuous_const
  have closedH : IsClosed H := closed_represented_bounded_in R F hF
  refine ⟨U ∩ Hᶜ,?_,openU.inter closedH.isOpen_compl,?_,?_⟩
  · intro D hD hin
    have hm : (μ D).mass ≤ R := by
      exact_mod_cast ((mass_eq_ball_area (area D)).trans_le hD.1.le : ((μ D).mass : ℝ) ≤ R)
    exact hD.2 ⟨μ D,hm,hin,area D⟩
  · change areaValue _ C < |areaValue _ C|+1
    linarith [le_abs_self (areaValue (ballBody _) C)]
  · rintro ⟨ν,_,hνF,hν⟩
    have he : ν = μ C := FiniteMeasure.toMeasure_injective (hν.unique (area C))
    apply hC
    change μ C ∈ F
    rwa [← he]

end AFEquality
