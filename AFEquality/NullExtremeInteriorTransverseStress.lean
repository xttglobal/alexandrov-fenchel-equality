/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NullExtremeInteriorPhysicalData

/-! Express the transverse block of the signed stress as a multiple
of the outer product of the two-dimensional partner direction. -/

noncomputable section
namespace AFEquality.NullExtremeInterior.CommonPatch
open Set Metric Filter MeasureTheory Extrusion Parabolic WallEdge
open Extrusion.MixedChartWindow Extrusion.PolarPair
open scoped Topology

variable {Ω F a R} {S : GapNullBall Ω F a R} {σ : Equiv.Perm (Fin 3)} (C : CommonPatch S σ)

theorem transverse_stress {ζ : Space 3 → ℝ} (t : TestOn C.P.O ζ) (i j : Fin 2) :
    (∑ p, ∑ q, ∫ᵛ x, ζ x * projection (fun l => C.P.slope x l) i p *
      projection (fun l => C.P.slope x l) j q ∂•((ballWindow S).coefficient 0 (pairEntries (S:=S) (σ:=σ)) p q)) =
    ∫ x, ζ x * ((ballWindow S).hessianCoefficientDensity 0 (pairEntries (S:=S) (σ:=σ)) 2 2 x *
      C.partnerVector x i * C.partnerVector x j) ∂(ballWindow S).traceMass 0 (pairEntries (S:=S) (σ:=σ)) := by
  let W := ballWindow S
  let B := pairEntries (S:=S) (σ:=σ)
  let d (p q : Fin 3) := W.hessianCoefficientDensity 0 B p q
  let T (p q : Fin 3) (x : Space 3) := ζ x * projection (fun l => C.P.slope x l) i p *
    projection (fun l => C.P.slope x l) j q
  have cp (h : Fin 2) (p : Fin 3) : Continuous fun w : Space 2 => projection (fun l => w l) h p := by
    fin_cases h <;> fin_cases p <;> simp [projection] <;> fun_prop
  have bounded (p q) : BoundedBorel (T p q) := by
    have ct : Continuous (T p q) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      by_cases hx : x∈C.P.O
      · have ch := C.P.continuousSlope.continuousAt (C.P.openSet.mem_nhds hx)
        exact (t.1.continuous.continuousAt.mul ((cp i p).continuousAt.comp ch)).mul ((cp j q).continuousAt.comp ch)
      · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (t.2.2 h))] with z hz
        simp [T,hz]
    have cs : HasCompactSupport (T p q) := t.2.1.mul_right.mul_right
    exact ⟨ct.measurable,cs.exists_bound_of_continuous ct⟩
  have it (p q) : Integrable (fun x => T p q x*d p q x) (W.traceMass 0 B) := by
    have den : Integrable (d p q) (W.traceMass 0 B) := SignedMeasure.integrable_rnDeriv _ _
    exact den.bdd_mul (bounded p q).1.aestronglyMeasurable (ae_of_all _ (bounded p q).2.choose_spec)
  have id (p q) := W.coefficient_integral_trace 0 B p q (T p q) (bounded p q)
  change (∑ p, ∑ q, ∫ᵛ x, T p q x ∂•(W.coefficient 0 B p q))=_
  simp_rw [id]
  change (∑ p, ∑ q, ∫ x, T p q x*d p q x ∂W.traceMass 0 B)=_
  have row (p : Fin 3) := integral_finsetSum Finset.univ (fun q _ => it p q)
  simp_rw [←row]
  rw [← integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ => it p q))]
  apply integral_congr_ae
  filter_upwards [C.rank_one] with x h
  by_cases hx : x∈C.P.O
  · have mat (p q) : d p q x = d 2 2 x * atHeight (C.Q.slope x) 1 p * atHeight (C.Q.slope x) 1 q := h hx p q
    have eval (k : Fin 2) : (∑ p : Fin 3, projection (fun l => C.P.slope x l) k p *
        atHeight (C.Q.slope x) 1 p) = C.partnerVector x k := by
      rw [C.vector_agrees hx]
      fin_cases k <;> simp [projection,atHeight,Fin.sum_univ_three] <;> ring
    change (∑ p, ∑ q, T p q x*d p q x)=_
    calc
      _ = ∑ p, ∑ q, T p q x * (d 2 2 x * atHeight (C.Q.slope x) 1 p * atHeight (C.Q.slope x) 1 q) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => congrArg (T p q x * ·) (mat p q)
      _ = _ := by rw [←eval i,←eval j]; simp only [Fin.sum_univ_three,T]; ring
  · have zero := image_eq_zero_of_notMem_tsupport (fun h => hx (t.2.2 h))
    simp [T,zero]

end AFEquality.NullExtremeInterior.CommonPatch
