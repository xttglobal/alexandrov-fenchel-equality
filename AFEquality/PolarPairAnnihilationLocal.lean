/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolarPairAnnihilation
import AFEquality.PolarPairAnnihilationRegularization

/-! The nonsmooth transverse pair formula for the original local entries.
The approximation is constructed from a support representative of the
partner on the window. -/

noncomputable section
namespace AFEquality.Extrusion.PolarPair
open Set Filter MeasureTheory Matrix MixedChartWindow WallEdge NullExtremeInterior
open scoped ContDiff Topology
variable {Y : Type*} [MeasurableSpace Y]

theorem transverse_pair (β : Measure Y) [SFinite β] (I : Set ℝ) (b : Y → Space 3) (labelSlope : Y → Vec 2)
    (A B : Y → Mat 2) (W : MixedChartWindow 3) (i : Fin 4) (f g : W.Entry) (H : Tensor 3)
    {O : Set (Space 3)} (op : IsOpen O) (sub : O ⊆ interior W.region) (hess : IsHessianOn H f.val O)
    (box : ∀ y s, s ∈ I → chordPoint b labelSlope (y,s) ∈ W.region)
    (rep : RepresentsHessian H O (β.prod (volume.restrict I)) (chordPoint b labelSlope)
      (fun z => lifted (labelSlope z.1) (pencil A B z)))
    (sym : ∀ᵐ z ∂β.prod (volume.restrict I), (lifted (labelSlope z.1) (pencil A B z))ᵀ =
      lifted (labelSlope z.1) (pencil A B z))
    (w : Space 3 → Vec 2)
    (label : ∀ᵐ z ∂β.prod (volume.restrict I), w (chordPoint b labelSlope z) = labelSlope z.1)
    (k : Y → Measure ℝ) (bend : ∀ y, IsBendOn (fun s => g.val (chordPoint b labelSlope (y,s))) I (k y))
    (ζ : Space 3 → ℝ) (test : TestOn O ζ) (a c : Fin 2)
    (ct : ∀ p q, Continuous (transverseTest ζ w a c p q))
    (compact : ∀ y, HasCompactSupport (chordTest b labelSlope A B ζ a c y))
    (inside : ∀ y, tsupport (chordTest b labelSlope A B ζ a c y) ⊆ I)
    (int : Integrable (fun y => ∫ s, ‖deriv (deriv (chordTest b labelSlope A B ζ a c y)) s‖) β) :
    stressTest W i (Fin.cons g (fun _ => f)) (transverseTest ζ w a c) =
      ∫ y, ∫ s, chordTest b labelSlope A B ζ a c y s ∂(k y) ∂β := by
  obtain ⟨g',G,M,agree,smooth,approx,bounded⟩ := exists_bounded_smooth_approx W i g
  have bend' (y) : IsBendOn (fun s => g'.val (chordPoint b labelSlope (y,s))) I (k y) := by
    intro ψ hψ cψ sψ
    rw [bend y ψ hψ cψ sψ]
    apply integral_congr_ae
    filter_upwards with s
    by_cases hs : s ∈ I
    · rw [agree (box y s hs)]
    · have no : deriv (deriv ψ) s = 0 :=
        deriv_of_notMem_tsupport fun hh => hs (sψ (tsupport_deriv_subset hh))
      simp [no]
  let F : Fin 2 → W.Entry := Fin.cons g (fun _ => f)
  let F' : Fin 2 → W.Entry := Fin.cons g' (fun _ => f)
  have slots : ∀ j, EqOn (F j).val (F' j).val W.region :=
    Fin.cases agree.symm (fun _ _ _ => rfl)
  have eq : stressTest W i (Fin.cons g (fun _ => f)) (transverseTest ζ w a c) =
      stressTest W i (Fin.cons g' (fun _ => f)) (transverseTest ζ w a c) := by
    unfold stressTest
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    exact congrArg (fun m : SignedMeasure (Space 3) => ∫ᵛ x, transverseTest ζ w a c p q x ∂•m)
      (stress_congr W i F F' slots (coordinateAxis p) (coordinateAxis q))
  rw [eq]
  exact transverse_pair_of_pencil β I b labelSlope A B W i f g' H op sub hess rep sym w label k bend' ζ test a c
    ct compact inside (fun y s hs => W.subset (box y s (inside y hs))) G smooth approx M
    (fun n y s hs => bounded n _ (box y s (inside y hs))) (int.const_mul M)

end AFEquality.Extrusion.PolarPair
