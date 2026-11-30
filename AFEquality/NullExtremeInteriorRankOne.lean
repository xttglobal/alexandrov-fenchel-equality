/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NullExtremeInteriorPairDirection

/-! Rank-one factorization of the stress density in chord coordinates. -/

noncomputable section
namespace AFEquality.NullExtremeInterior
open Set MeasureTheory Extrusion Parabolic
open Extrusion.MixedChartWindow

theorem pair_density_on_chords (W : MixedChartWindow 3) (i : Fin 4) (B : Fin 2 → W.Entry) (f : W.Entry)
    (P : ChordPatch W.domain f.val) (D U : Set (Space 3)) (od : IsOpen D) (ou : IsOpen U)
    (inside : D ⊆ interior W.region) (sub : U ⊆ D) (patch : U ⊆ P.O)
    (K : Set (Space 2)) (ck : IsCompact K) (labels : MapsTo P.label U K)
    (base : ∀ y∈K, atHeight y 0 ∈ P.O) (zero : W.mass i (Fin.cons f B) D=0) :
    ∀ᵐ x ∂W.traceMass i B, x ∈ U → ∀ j k : Fin 3,
      W.hessianCoefficientDensity i B j k x = W.hessianCoefficientDensity i B 2 2 x *
        (atHeight (P.slope x) 1 j) * (atHeight (P.slope x) 1 k) := by
  have allrow := ae_all_iff.mpr fun l => ae_all_iff.mpr fun j =>
    transverse_row_zero W i B f P D U od ou inside sub patch K ck labels base zero l j
  filter_upwards [allrow] with x h hx
  let M (j k : Fin 3) := W.hessianCoefficientDensity i B j k x
  let v := atHeight (P.slope x) 1
  have sym (j k : Fin 3) : M j k=M k j := congrArg (fun m : SignedMeasure (Space 3) => m.rnDeriv (W.traceMass i B) x)
    (W.mixedHessianTensor_symm i B _ _)
  have row (j k : Fin 3) : M j k=v j*M 2 k := by
    fin_cases j
    · simpa [M,v,atHeight] using h (0:Fin 2) k hx
    · simpa [M,v,atHeight] using h (1:Fin 2) k hx
    · simp [v]
  intro j k
  change M j k=M 2 2*v j*v k
  rw [row j k,sym 2 k,row k 2]
  ring

end AFEquality.NullExtremeInterior
