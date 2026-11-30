/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChordHessianKernelChart

/-! The compact continuous-test form of the horizontal reconstruction. -/

noncomputable section
namespace AFEquality.ChordHessianKernel
open Set Filter MeasureTheory Matrix WallEdge Extrusion NullExtremeInterior
open scoped Topology

variable {Ω : Set (Space 3)} {f : Space 3 → ℝ} (P : ChordPatch Ω f)

def projectionEntry (a : Fin 2) (i : Fin 3) (x : Space 3) :=
  PolarPair.projection (fun k => P.slope x k) a i

theorem continuous_projectionEntry (a : Fin 2) (i : Fin 3) :
    ContinuousOn (projectionEntry P a i) P.O := by
  have c (k : Fin 2) := ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) k).comp_continuousOn P.continuousSlope).neg
  fin_cases a <;> fin_cases i <;> simp [projectionEntry,PolarPair.projection] <;> first | exact continuousOn_const | exact c _

theorem chord_horizontal_test (op : IsOpen Ω) (cv : ConvexOn ℝ Ω f) (H : Tensor 3)
    (hf : IsHessianOn H f P.O) (i j : Fin 3) (ζ : Space 3 → ℝ) (ct : Continuous ζ)
    (cs : HasCompactSupport ζ) (sub : tsupport ζ ⊆ P.O) :
    (∫ᵛ x, ζ x ∂•(H i j)) = ∑ a : Fin 2, ∑ b : Fin 2,
      ∫ᵛ x, ζ x*(projectionEntry P a i x*projectionEntry P b j x) ∂•(H a.castSucc b.castSucc) := by
  let F (a b : Fin 2) (x : Space 3) := ζ x*(projectionEntry P a i x*projectionEntry P b j x)
  have bounded (a b) : BoundedBorel (F a b) := by
    apply bounded_test _ cs.mul_right
    apply continuous_of_tsupport
    intro x hx
    have neigh := P.openSet.mem_nhds (sub (tsupport_mul_subset_left hx))
    exact ct.continuousAt.mul (((continuous_projectionEntry P a i).continuousAt neigh).mul
      ((continuous_projectionEntry P b j).continuousAt neigh))
  let term (a b : Fin 2) (x : Space 3) := F a b x*density H x a.castSucc b.castSucc
  have int (a b) : Integrable (term a b) (control H) :=
    ((bounded a b).mul (density_bounded H _ _)).integrable _
  rw [← integral_density H i j (bounded_test ct cs)]
  change _ = ∑ a, ∑ b, ∫ᵛ x, F a b x ∂•(H a.castSucc b.castSucc)
  simp_rw [← integral_density H _ _ (bounded _ _)]
  change _ = ∑ a, ∑ b, ∫ x, term a b x ∂control H
  simp_rw [← integral_finsetSum _ (fun b _ => int _ b)]
  rw [← integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => int a b))]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' P.openSet.measurableSet).mp (chord_matrix P op cv H hf)] with x hx
  by_cases ho : x ∈ P.O
  · have eq := congrArg (fun m : PolarPair.Mat 3 => m i j) (hx ho)
    change density H x i j = _ at eq
    rw [eq]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      dsimp [term,F,projectionEntry,ChordHessianKernel.horizontal]; ring
  · simp [term,F,image_eq_zero_of_notMem_tsupport (fun h => ho (sub h))]

end AFEquality.ChordHessianKernel
