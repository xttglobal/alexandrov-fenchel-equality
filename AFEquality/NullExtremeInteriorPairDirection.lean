/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NullExtremeInteriorWeightedFlux
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! On a patch of original chords the mixed pair stress of the other two
entries has rank at most one and points in the chord direction. -/

noncomputable section
namespace AFEquality.NullExtremeInterior
open Set MeasureTheory Extrusion Parabolic
open Extrusion.MixedChartWindow
open scoped ContDiff Topology

private theorem bounded_extension {K : Set (Space 2)} (ck : IsCompact K) (f : Space 2 → ℝ)
    (cf : ContinuousOn f K) : ∃ g : Space 2 → ℝ, BoundedBorel g ∧ EqOn g f K := by
  obtain ⟨c,bc⟩ := ck.exists_bound_of_continuousOn cf
  let g := K.indicator f
  have mg : Measurable g := by
    apply measurable_of_restrict_of_restrict_compl ck.measurableSet
    · simpa only [g,restrict_def,indicator_of_mem,Subtype.coe_prop] using cf.restrict.measurable
    · have h : Kᶜ.restrict g=fun _ => 0 := funext fun x => indicator_of_notMem x.property _
      rw [h]; exact measurable_const
  refine ⟨g,⟨mg,max 0 c,?_⟩,fun x hx => indicator_of_mem hx _⟩
  intro x
  by_cases hx : x ∈ K
  · change ‖K.indicator f x‖ ≤ _
    rw [indicator_of_mem hx]; exact (bc x hx).trans (le_max_right _ _)
  · simp [g,indicator_of_notMem hx]

private def coordTest (k : Fin 3) (ζ : Space 3 → ℝ) (x : Space 3) := ζ x*x k

private theorem coord_cont (k : Fin 3) : ContDiff ℝ ∞ (fun z : Space 3 => z k) := (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff

private theorem rowFlux_coordTest (W : MixedChartWindow 3) (i : Fin 4) (B : Fin 2 → W.Entry)
    (ζ : Space 3 → ℝ) (cζ : ContDiff ℝ 1 ζ) (k j : Fin 3) (x : Space 3) :
    W.rowFlux i B (coordTest k ζ) j x=x k * W.rowFlux i B ζ j x + ζ x*W.clippedDensity i B k j x := by
  classical
  have coord (a : Fin 3) : axisDerivative (coordTest k ζ) a x =
      x k*axisDerivative ζ a x + ζ x*(if a=k then 1 else 0) := by
    let L := EuclideanSpace.proj (𝕜 := ℝ) k
    have der := ((cζ.differentiable (by decide) x).hasFDerivAt.mul (L.hasFDerivAt (x:=x))).fderiv
    change fderiv ℝ (ζ * ⇑L) x (coordinateAxis a) = _
    rw [der]
    simp [L,coordinateAxis,EuclideanSpace.single_apply,axisDerivative,eq_comm,mul_comm,add_comm]
  unfold rowFlux
  simp only [coord,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  congr 1
  simp [ite_mul,mul_ite]

/-- Two normal rows vanish after subtracting the corresponding slope times
the height row. The argument tests the divergence by a coordinate times a
test function, and subtracts the same test weighted by its chord intercept. -/
theorem transverse_row_zero (W : MixedChartWindow 3) (i : Fin 4) (B : Fin 2 → W.Entry) (f : W.Entry)
    (P : ChordPatch W.domain f.val) (D U : Set (Space 3)) (od : IsOpen D) (ou : IsOpen U)
    (inside : D ⊆ interior W.region) (sub : U ⊆ D) (patch : U ⊆ P.O)
    (K : Set (Space 2)) (ck : IsCompact K) (labels : MapsTo P.label U K)
    (base : ∀ y∈K, atHeight y 0 ∈ P.O) (zero : W.mass i (Fin.cons f B) D=0) (l : Fin 2) (j : Fin 3) :
    ∀ᵐ x ∂W.traceMass i B, x ∈ U →
      W.hessianCoefficientDensity i B l.castSucc j x = P.slope x l * W.hessianCoefficientDensity i B 2 j x := by
  classical
  let τ := W.traceMass i B
  let H (k : Fin 3) := W.clippedDensity i B k j
  obtain ⟨g,bg,agree⟩ := bounded_extension ck (fun y => P.w y l)
    ((PiLp.continuous_apply 2 _ l).comp_continuousOn (P.continuous_w base))
  obtain ⟨q,bq,intercept⟩ := bounded_extension ck (fun y : Space 2 => y l) (PiLp.continuous_apply 2 _ l).continuousOn
  let G := g ∘ P.measurableLabel
  let Q := q ∘ P.measurableLabel
  have lift {v : Space 2 → ℝ} (h : BoundedBorel v) : BoundedBorel (v ∘ P.measurableLabel) :=
    ⟨h.1.comp P.measurable_label,h.2.imp fun _ b x => b _⟩
  have normOn {x} (hx : x∈U) : G x=P.slope x l := by
    have eq := P.chartPoint_label (patch hx) (base _ (labels hx))
    have line := P.forward_line (base _ (labels hx)) (x 2)
    rw [eq] at line
    have along := P.along _ (base _ (labels hx)) x (patch hx) line
    change g (P.O.indicator P.label x)=_
    rw [indicator_of_mem (patch hx),agree (labels hx)]
    exact congrArg (fun z : Space 2 => z l) along.symm
  have labelOn {x} (hx : x∈U) : Q x=x l.castSucc-x 2*G x := by
    change q (P.O.indicator P.label x)=_
    rw [indicator_of_mem (patch hx),intercept (labels hx),normOn hx]
    change (horizontal x-x 2 • P.slope x) l=_
    fin_cases l <;> simp [horizontal]
  let A := fun x => H l.castSucc x-G x*H 2 x
  have intA : Integrable A τ := ((W.clippedDensity_bounded i B l.castSucc j).integrable _).sub
    (((lift bg).mul (W.clippedDensity_bounded i B 2 j)).integrable _)
  have test (ζ : Space 3 → ℝ) (cζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ) (hs : tsupport ζ ⊆ U) :
      (∫ x, ζ x • A x ∂τ)=0 := by
    let T := fun ψ => W.rowFlux i B ψ j
    have c (k : Fin 3) : ContDiff ℝ 1 (coordTest k ζ) := (cζ.mul (coord_cont k)).of_le (by decide)
    have supp (k : Fin 3) : tsupport (coordTest k ζ) ⊆ tsupport ζ := tsupport_mul_subset_left
    have comp (k : Fin 3) : HasCompactSupport (coordTest k ζ) := hc.mul_right
    have cz : ContDiff ℝ 1 ζ := cζ.of_le (by decide)
    have z1 := W.rowFlux_zero i B (c l.castSucc) (comp _) ((supp _).trans (hs.trans (sub.trans inside))) j
    have z2 := chord_weighted_rowFlux W i B f P D od inside zero (coordTest 2 ζ) (c _) (comp _)
      ((supp _).trans (hs.trans sub)) ((supp _).trans (hs.trans patch))
      (fun x hx => base _ (labels (hs (supp _ hx)))) j g bg
    have z3 := chord_weighted_rowFlux W i B f P D od inside zero ζ cz hc (hs.trans sub) (hs.trans patch)
      (fun x hx => base _ (labels (hs hx))) j q bq
    have int1 := (W.rowFlux_bounded i B (c _) (comp l.castSucc) j).integrable τ
    have int2 := ((lift bg).mul (W.rowFlux_bounded i B (c _) (comp 2) j)).integrable τ
    have int3 := ((lift bq).mul (W.rowFlux_bounded i B cz hc j)).integrable τ
    calc
      _ = ∫ x, (T (coordTest l.castSucc ζ) x-G x*T (coordTest 2 ζ) x)-Q x*T ζ x ∂τ := by
        apply integral_congr_ae
        apply ae_of_all
        intro x
        dsimp only [T,A,H,smul_eq_mul]
        rw [rowFlux_coordTest W i B ζ cz,rowFlux_coordTest W i B ζ cz]
        by_cases hx : x∈U
        · rw [labelOn hx]; ring
        · rw [W.rowFlux_zero_off i B (fun h => hx (hs h)) j]; ring
      _ = 0 := by
        calc
          _ = (∫ x, T (coordTest l.castSucc ζ) x-G x*T (coordTest 2 ζ) x ∂τ) -
              (∫ x, Q x*T ζ x ∂τ) := integral_sub (int1.sub int2) int3
          _ = _ := by
            rw [show (∫ x, T (coordTest l.castSucc ζ) x-G x*T (coordTest 2 ζ) x ∂τ) =
              (∫ x, T (coordTest l.castSucc ζ) x ∂τ)-(∫ x, G x*T (coordTest 2 ζ) x ∂τ) from integral_sub int1 int2]
            simpa only [T,G,Q,Function.comp_apply,z1,z2,z3,τ,sub_zero]
  filter_upwards [ou.ae_eq_zero_of_integral_contDiff_smul_eq_zero (intA.locallyIntegrable.locallyIntegrableOn U) test,
    W.clippedDensity_eq i B l.castSucc j,W.clippedDensity_eq i B 2 j] with x h h1 h2 hx
  have e := h hx
  change H l.castSucc x-G x*H 2 x=0 at e
  simpa only [H,h1,h2,normOn hx] using sub_eq_zero.mp e

end AFEquality.NullExtremeInterior
