/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CompactWallStress
import AFEquality.LocalSupportConverse
import AFEquality.FullFlatCell

/-! Rigidity of a compact planar wall. Once the restricted cofactor is
divergence-free, the two-dimensional mixed-area support theorem gives affinity
up to the boundary of the wall. -/

noncomputable section
namespace AFEquality.WallStress

open Set MeasureTheory Module Parabolic
open Extrusion.MixedChartWindow

private theorem quadratic_direction {Ω : Set (Space 2)} {x d : Space 2}
    (hd : d ∈ flatDirectionsOn Ω (fun y => ‖y‖^2/2) x) : d = 0 := by
  obtain ⟨t,ht,_,_,eq⟩ := hd
  have par := parallelogram_law_with_norm ℝ x (t • d)
  change ‖x+t • d‖^2/2+‖x-t • d‖^2/2=2*(‖x‖^2/2) at eq
  have z : ‖t • d‖ = 0 := by nlinarith only [eq,par,sq_nonneg ‖t • d‖]
  exact (smul_eq_zero.mp (norm_eq_zero.mp z)).resolve_left ht.ne'

/-- A vanishing planar isotropic mixed mass forces the full flat at each interior point. -/
theorem full_flat_of_zero_trace (W : Extrusion.MixedChartWindow 2) (i : Fin 3) (U : W.Entry)
    {K : Set (Space 2)} (hc : IsCompact K) (inside : K ⊆ interior W.region)
    (zero : (W.mass i (Fin.cons W.isotropicQuadratic (fun _ : Fin 1 => U))).real (interior K) = 0)
    {x : Space 2} (hx : x ∈ interior K) :
    Submodule.span ℝ (flatDirectionsOn W.domain U.val x) = ⊤ := by
  classical
  let E : Fin 2 → W.Entry := Fin.cons W.isotropicQuadratic (fun _ : Fin 1 => U)
  let F := fun j => (E j).val
  have hΩ : K ⊆ W.domain := inside.trans (interior_subset.trans W.subset)
  have xΩ := hΩ (interior_subset hx)
  by_contra proper
  have rank := Submodule.finrank_lt proper
  rw [finrank_euclideanSpace,Fintype.card_fin] at rank
  have pos := lower_two_open W.isOpen isOpen_interior
    (hc.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hc.isClosed))
    ((closure_minimal interior_subset hc.isClosed).trans hΩ) F (fun j => (E j).property) hx
  have ext (I : Finset (Fin 2)) (ne : I.Nonempty) :
      finrank ℝ (Submodule.span ℝ (flatDirectionsOn W.domain (∑ j ∈ I, F j) x))+I.card ≤ 2 := by
    let P := Submodule.span ℝ (flatDirectionsOn W.domain (∑ j ∈ I, F j) x)
    change finrank ℝ P+I.card ≤ 2
    have incl (j) (hj : j ∈ I) :
        flatDirectionsOn W.domain (∑ k ∈ I, F k) x ⊆ flatDirectionsOn W.domain (F j) x :=
      fun d h => (flatDirectionsOn_sum W.isOpen W.convex xΩ F (fun k => (E k).property) I d).mp h j hj
    by_cases h : 0 ∈ I
    · have bot : P = ⊥ := by
        apply le_antisymm _ bot_le
        apply Submodule.span_le.mpr
        intro d hd
        exact quadratic_direction (incl 0 h hd)
      rw [bot,finrank_bot,zero_add]
      exact I.card_le_univ.trans_eq (Fintype.card_fin 2)
    · have one (j : Fin 2) (hj : j ∈ I) : j = 1 := by fin_cases j <;> simp_all
      obtain ⟨j,hj⟩ := ne
      have h1 : (1:Fin 2) ∈ I := one j hj ▸ hj
      have small : finrank ℝ P ≤ finrank ℝ (Submodule.span ℝ (flatDirectionsOn W.domain U.val x)) :=
        Submodule.finrank_mono (Submodule.span_mono (incl 1 h1))
      have card := Finset.card_le_card (show I ⊆ {1} from fun k hk => Finset.mem_singleton.mpr (one k hk))
      rw [Finset.card_singleton] at card
      omega
  have ge := pos ext
  change (W.mass i E).real (interior K) = 0 at zero
  rw [W.mass_open i E isOpen_interior, inter_eq_left.mpr (interior_subset.trans inside)] at zero
  exact ge.ne' zero

/-- The planar function agrees with a single affine function on the whole compact wall. -/
theorem compact_wall_affine (W : Extrusion.MixedChartWindow 2) (i : Fin 3) (U : W.Entry)
    {K Ω : Set (Space 2)} (ho : IsOpen Ω) (hc : IsCompact K) (cv : Convex ℝ K)
    (ne : (interior K).Nonempty) (inside : K ⊆ Ω) (region : K ⊆ interior W.region)
    (div : ColumnDivergenceFree Ω (cutTensor (fun v w =>
      W.mixedHessianTensor i (fun _ : Fin 1 => U) v w) K)) :
    ∃ (p : Space 2 →L[ℝ] ℝ) (b : ℝ), ∀ z ∈ K, U.val z = p z+b := by
  classical
  let B := fun _ : Fin 1 => U
  have van := compact_mixedHessian_zero W i B ho hc inside div
  have trace := congrArg (fun μ : SignedMeasure (Space 2) => μ (interior K)) (W.mixedHessianTensor_trace i B)
  have diag (a : Fin 2) : W.mixedHessianTensor i B (coordinateAxis a) (coordinateAxis a) (interior K)=0 := by
    have e := congrArg (fun μ : SignedMeasure (Space 2) => μ (interior K)) (van a a)
    simpa [VectorMeasure.restrict_apply _ hc.measurableSet isOpen_interior.measurableSet,
      inter_eq_left.mpr (interior_subset : interior K ⊆ K),axis,coordinateAxis] using e
  simp only [sum_apply,diag,Finset.sum_const_zero,Measure.toSignedMeasure_apply_measurable isOpen_interior.measurableSet] at trace
  have full {z : Space 2} (hz : z ∈ interior K) :=
    full_flat_of_zero_trace W i U hc region trace.symm hz
  have domain : K ⊆ W.domain := region.trans (interior_subset.trans W.subset)
  obtain ⟨x,hx⟩ := ne
  obtain ⟨p,hp⟩ := subgradOn_nonempty W.isOpen U.property (domain (interior_subset hx))
  let C := contactSet W.domain U.val p
  have xc : x ∈ C := ⟨domain (interior_subset hx),hp⟩
  let b := U.val x-p x
  let A := {z : interior K | U.val z-p z=b}
  have eqIn (z : interior K) (hz : z ∈ A) : (z : Space 2) ∈ C := by
    refine ⟨domain (interior_subset z.property),fun w hw => ?_⟩
    have low := hp w hw
    change U.val x+p (w-x) ≤ U.val w at low
    change U.val z-p z=U.val x-p x at hz
    rw [map_sub] at low ⊢
    linarith
  have cont : Continuous (fun z : interior K => U.val z) :=
    continuousOn_iff_continuous_restrict.mp ((U.property.continuousOn W.isOpen).mono (interior_subset.trans domain))
  have closed : IsClosed A := isClosed_eq (cont.sub (p.continuous.comp continuous_subtype_val)) continuous_const
  have opened : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have zc := eqIn z hz
    have top := full z.property
    rw [flatDirectionsOn_eq_lineGerms U.property zc.1 zc.2,Submodule.span_eq] at top
    have hi := (lineGerms_eq_top_iff (convex_contactSet U.property p) zc).mp top
    filter_upwards [continuous_subtype_val.continuousAt (isOpen_interior.mem_nhds hi)] with w hw
    exact contact_intercept (show (w:Space 2) ∈ C from interior_subset hw) xc
  letI := Subtype.preconnectedSpace cv.interior.isPreconnected
  have entire := (show IsClopen A from ⟨closed,opened⟩).eq_univ ⟨⟨x,hx⟩,rfl⟩
  have eqInterior : EqOn U.val (fun z => p z+b) (interior K) := by
    intro z hz
    have ha : (⟨z,hz⟩ : interior K) ∈ A := entire ▸ mem_univ _
    change U.val z-p z=b at ha
    linarith
  refine ⟨p,b,?_⟩
  apply eqInterior.of_subset_closure
  · exact (U.property.continuousOn W.isOpen).mono domain
  · exact (p.continuous.add continuous_const).continuousOn
  · exact interior_subset
  · rw [cv.closure_interior_eq_closure_of_nonempty_interior ⟨x,hx⟩]
    exact subset_closure

end AFEquality.WallStress
