/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NullExtremeInteriorCommonPatch
import AFEquality.RuledEnvelopeChart
import AFEquality.NullExtremeInteriorRankOne
import AFEquality.HessianTraceIntegrals
import AFEquality.WallEdgeTensor
import AFEquality.PolarPairAnnihilationAlgebra

/-! The chart, the null mixed triple and the normalized transverse partner
direction are determined by the original data. -/

noncomputable section
namespace AFEquality.NullExtremeInterior
open Set MeasureTheory Metric Extrusion Parabolic RuledQuadric
open Extrusion.MixedChartWindow
open scoped Topology

def ballWindow {Ω F a R} (S : GapNullBall Ω F a R) : MixedChartWindow 3 :=
  ⟨Ω,S.open_domain,(S.convex 0).1,closedBall a R,isCompact_closedBall ..,
    ⟨a,mem_closedBall_self S.positive.le⟩,S.contains⟩

def ballEntry {Ω F a R} (S : GapNullBall Ω F a R) (j : Fin 3) : (ballWindow S).Entry :=
  ⟨F j,S.convex j⟩

namespace CommonPatch
variable {Ω F a R} {S : GapNullBall Ω F a R} {σ : Equiv.Perm (Fin 3)} (C : CommonPatch S σ)

def partnerVector (x : Space 3) : Space 2 := C.P.O.indicator (fun z => C.Q.slope z-C.P.slope z) x

theorem vector_agrees {x} (hx : x∈C.P.O) : C.partnerVector x=C.Q.slope x-C.P.slope x :=
  indicator_of_mem hx _

theorem vector_nonzero {x} (hx : x∈C.P.O) : C.partnerVector x ≠ 0 := by
  rw [C.vector_agrees hx]; exact sub_ne_zero.mpr (Ne.symm (C.neQ _ hx))

theorem vector_measurable : Measurable C.partnerVector := by
  apply measurable_of_restrict_of_restrict_compl (s:=C.P.O) C.P.openSet.measurableSet
  · have eq : C.P.O.restrict C.partnerVector=C.P.O.restrict (fun x => C.Q.slope x-C.P.slope x) :=
      funext fun x => C.vector_agrees x.property
    rw [eq]
    exact ((C.Q.continuousSlope.mono C.inQ).sub C.P.continuousSlope).restrict.measurable
  · have eq : C.P.Oᶜ.restrict C.partnerVector=fun _ => 0 := by
      funext x
      have hx : (x : Space 3) ∉ C.P.O := x.property
      simp only [restrict_def,partnerVector,indicator_of_notMem hx]
    rw [eq]; exact measurable_const

theorem vector_bounded : ∃ D : ℝ, ∀ x, ‖C.partnerVector x‖≤D := by
  obtain ⟨D,bd⟩ := C.bounded
  refine ⟨max 0 D,fun x => ?_⟩
  by_cases hx : x∈C.P.O
  · rw [C.vector_agrees hx]; exact (bd _ hx).trans (le_max_right ..)
  · simp [partnerVector,hx]

abbrev pairEntries : Fin 2 → (ballWindow S).Entry := Fin.cons (ballEntry S (σ 2)) (fun _ => ballEntry S (σ 0))

theorem original_mass_zero : (ballWindow S).mass 0 (Fin.cons (ballEntry S (σ 1)) (pairEntries (S:=S) (σ:=σ))) (ball a R)=0 := by
  let B : Fin 3 → (ballWindow S).Entry := Fin.cons (ballEntry S (σ 1)) (pairEntries (S:=S) (σ:=σ))
  have inside : ball a R ⊆ interior (ballWindow S).region := interior_maximal ball_subset_closedBall isOpen_ball
  rw [← measureReal_eq_zero_iff (measure_ne_top _ _),(ballWindow S).mass_open 0 B isOpen_ball,inter_eq_left.mpr inside]
  let τ := ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 1 2)).trans σ
  have eq : (fun j => (B j).val)=F ∘ τ := by funext j; fin_cases j <;> rfl
  rw [eq,mixedMass_permute]; exact S.nullity

theorem rank_one : ∀ᵐ x ∂(ballWindow S).traceMass 0 (pairEntries (S:=S) (σ:=σ)), x ∈ C.P.O → ∀ j k : Fin 3,
    (ballWindow S).hessianCoefficientDensity 0 (pairEntries (S:=S) (σ:=σ)) j k x =
    (ballWindow S).hessianCoefficientDensity 0 (pairEntries (S:=S) (σ:=σ)) 2 2 x *
      atHeight (C.Q.slope x) 1 j * atHeight (C.Q.slope x) 1 k :=
  pair_density_on_chords (ballWindow S) 0 _ (ballEntry S (σ 1)) C.Q (ball a R) C.P.O
    isOpen_ball C.P.openSet (interior_maximal ball_subset_closedBall isOpen_ball)
    C.inBall C.inQ C.K C.compactK C.labels C.base (original_mass_zero (S:=S) (σ:=σ))

end CommonPatch
end AFEquality.NullExtremeInterior
