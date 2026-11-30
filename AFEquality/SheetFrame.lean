/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SheetRescaledWidth
import AFEquality.EuclideanChartMass

noncomputable section
namespace AFEquality.Parabolic
open Set Extrusion Metric
open scoped Topology

theorem sheetBlock_convex (l T : ℝ) : Convex ℝ (sheetBlock l T) := by
  have eq : sheetBlock l T = ((EuclideanSpace.projₗ (𝕜:=ℝ) (0:Fin 3)) ⁻¹' Icc (-l) l) ∩
      ((EuclideanSpace.projₗ (𝕜:=ℝ) (1:Fin 3)) ⁻¹' Icc (-T) T) ∩
      ((EuclideanSpace.projₗ (𝕜:=ℝ) (2:Fin 3)) ⁻¹' Icc (-T) T) := by
    ext x
    change (|x 0|≤l ∧ |x 1|≤T ∧ |x 2|≤T) ↔ (x 0∈Icc (-l) l ∧ x 1∈Icc (-T) T) ∧ x 2∈Icc (-T) T
    simp only [abs_le,mem_Icc,and_assoc]
  rw [eq]
  exact (((convex_Icc ..).linear_preimage _).inter ((convex_Icc ..).linear_preimage _)).inter ((convex_Icc ..).linear_preimage _)

theorem zero_sheetBlock {l T : ℝ} (lp : 0≤l) (tp : 0≤T) : (0 : Space 3)∈sheetBlock l T := by
  change |(0:Space 3) 0|≤_ ∧ |(0:Space 3) 1|≤_ ∧ |(0:Space 3) 2|≤_
  simpa using And.intro lp (And.intro tp tp)

def sheetFrame (L M : ℝ) (lp : 0<L) (mp : 0<M) : MixedChartWindow 3 where
  domain := sheetOpenBlock (L/8) (4*M)
  isOpen := sheetOpenBlock_open ..
  convex := sheetOpenBlock_convex ..
  region := sheetBlock (L/10) (3*M)
  compact := sheetBlock_compact ..
  nonempty := ⟨0,zero_sheetBlock (by positivity) (by positivity)⟩
  subset := sheetBlock_subset_open (by linarith) (by linarith)

theorem sheetFrame_inner {L M : ℝ} (lp : 0<L) (mp : 0<M) :
    sheetOpenBlock (L/12) (2*M) ⊆ interior (sheetFrame L M lp mp).region := by
  apply interior_maximal _ (sheetOpenBlock_open ..)
  exact fun x hx => ⟨by linarith [hx.1],by linarith [hx.2.1],by linarith [hx.2.2]⟩

theorem sheetTestSlab_open (L M : ℝ) : IsOpen (sheetTestSlab L M) := by
  have ch : Continuous height := by unfold height; fun_prop
  exact (sheetOpenBlock_open ..).inter ((isOpen_lt (PiLp.continuous_apply 2 _ (0:Fin 3)).abs continuous_const).inter
    ((isOpen_lt (PiLp.continuous_apply 2 _ (1:Fin 3)).abs continuous_const).inter
      ((isOpen_lt continuous_const ch).inter (isOpen_lt ch continuous_const))))

end AFEquality.Parabolic

