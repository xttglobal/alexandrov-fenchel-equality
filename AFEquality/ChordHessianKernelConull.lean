/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChordHessianKernel
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecificLimits.Basic

/-! A common full-measure set for all frozen directions on a chord patch. -/

noncomputable section
namespace AFEquality.ChordHessianKernel
open Set Filter MeasureTheory Metric Matrix TopologicalSpace Extrusion.PolarPair
open scoped Topology

def quad (M : Mat 3) (v : Space 3) := ∑ i, ∑ j, v i*v j*M i j

theorem quad_dot (M : Mat 3) (v : Space 3) :
    quad M v = (fun i => v i) ⬝ᵥ M *ᵥ (fun i => v i) := by
  simp only [quad,dotProduct,mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem quad_axis (M : Mat 3) (a : ℝ) (i : Fin 3) :
    quad M (a • WallEdge.axis i) = a^2*M i i := by
  classical
  simp [quad,WallEdge.axis,PiLp.smul_apply,
    mul_ite,ite_mul,Finset.sum_ite_eq',sq]

theorem ae_of_ae_neighborhood (μ : Measure (Space 3)) (O : Set (Space 3)) (p : Space 3 → Prop)
    (loc : ∀ x ∈ O, ∃ V ∈ 𝓝 x, ∀ᵐ z ∂μ.restrict V, p z) :
    ∀ᵐ z ∂μ.restrict O, p z := by
  choose! V near ok using loc
  obtain ⟨s,inc,ct,cover⟩ := countable_cover_nhdsWithin
    (fun x hx => mem_nhdsWithin_of_mem_nhds (near x hx))
  have ha := (ae_restrict_biUnion_iff (μ:=μ) V ct p).2 (fun x hx => ok x (inc hx))
  exact ha.filter_mono (ae_mono (Measure.restrict_mono_set μ cover))

def radius (n : ℕ) : ℝ := 1/(n+1)

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

/-- Only countably many exceptional sets are discarded. At each remaining
point the estimates for frozen vectors extend by continuity to the moving
direction, including on singular parts of μ. -/
theorem kernel_of_frozen_bounds (μ : Measure (Space 3)) (O : Set (Space 3))
    (M : Space 3 → Mat 3) (D : Space 3 → Space 3)
    (symm : ∀ᵐ x ∂μ.restrict O, (M x).IsSymm)
    (positive : ∀ v, ∀ᵐ x ∂μ.restrict O, 0 ≤ quad (M x) v)
    (upper : ∀ v n, ∀ᵐ x ∂μ.restrict O,
      dist v (D x) < radius n → quad (M x) v ≤ 18*(radius n)^2) :
    ∀ᵐ x ∂μ.restrict O, M x *ᵥ (fun i => D x i) = 0 := by
  obtain ⟨s,ct,ds⟩ := exists_countable_dense (Space 3)
  have allPos := (ae_ball_iff ct).2 fun v _ => positive v
  have allLe := (ae_ball_iff ct).2 fun v _ => ae_all_iff.2 (upper v)
  filter_upwards [symm,allPos,allLe] with x hs hp hu
  have c : Continuous (quad (M x)) := by unfold quad; fun_prop
  have pos (v : Space 3) : 0 ≤ quad (M x) v :=
    closure_minimal hp (isClosed_le continuous_const c) (ds v)
  have psd : (M x).PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_iff_isSymm.mpr hs,fun v => ?_⟩
    simpa [quad_dot] using pos (WithLp.toLp 2 v)
  have bound (n : ℕ) : quad (M x) (D x) ≤ 18*(radius n)^2 := by
    have incl : ball (D x) (radius n) ∩ s ⊆ {v | quad (M x) v ≤ 18*(radius n)^2} :=
      fun v hv => hu v hv.2 n hv.1
    exact closure_minimal incl (isClosed_le c continuous_const)
      (ds.open_subset_closure_inter isOpen_ball (mem_ball_self (radius_pos n)))
  have lim : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have z : quad (M x) (D x) = 0 := le_antisymm (by
    simpa using ge_of_tendsto' ((lim.pow 2).const_mul 18) bound) (pos _)
  exact ((psd.dotProduct_mulVec_zero_iff _).1 (by simpa [quad_dot] using z))

end AFEquality.ChordHessianKernel
