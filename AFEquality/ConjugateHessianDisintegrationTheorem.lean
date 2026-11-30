/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ConjugateHessianDisintegrationAction
import AFEquality.ChordHessianKernelHorizontal
import AFEquality.PolarPairAnnihilationDensity

/-! The full transported Hessian of a chord patch in the original
coordinates, in compact-test formulation. -/

noncomputable section
namespace AFEquality.ConjugateHessianDisintegration.Source
open Set Filter MeasureTheory Matrix Extrusion WallEdge NullExtremeInterior
open scoped Topology
variable {Ω : Set (Space 3)} {f : Space 3 → ℝ} {P : ChordPatch Ω f} (S : Source P)

private theorem horizontal_continuous (op : IsOpen Ω) (cv : ConvexOn ℝ Ω f) (H : Tensor 3)
    (hh : IsHessianOn H f P.O) (a b : Fin 2) {ζ : Space 3 → ℝ}
    (ct : Continuous ζ) (cs : HasCompactSupport ζ) (sub : tsupport ζ ⊆ S.N) :
    (∫ᵛ x, ζ x ∂•(H a.castSucc b.castSucc)) = ∫ z, ζ (S.X z)*S.C z a b ∂S.chartMeasure := by
  let k (z : Space 2 × ℝ) := S.C z a b
  let ν := (S.chartMeasure.withDensityᵥ k).map S.X
  have eval {g : Space 3 → ℝ} (cg : Continuous g) (sg : HasCompactSupport g) :
      (∫ᵛ x, g x ∂•ν) = ∫ z, g (S.X z)*k z ∂S.chartMeasure := by
    have bound := sg.exists_bound_of_continuous cg
    have bg : BoundedBorel (g ∘ S.X) := ⟨cg.measurable.comp S.X_measurable,bound.choose,fun x => bound.choose_spec _⟩
    letI := variation_finite (S.chartMeasure.withDensityᵥ k)
    unfold ν
    rw [VectorMeasure.integral_map S.X_measurable cg.aestronglyMeasurable (bg.integrable _)]
    exact density_test (S.C_integrable a b) bg
  have smooth (g) (t : TestOn S.N g) :
      (∫ᵛ x, g x ∂•(H a.castSucc b.castSucc)) = ∫ᵛ x, g x ∂•ν :=
    (S.horizontal_test op cv H hh a b t).trans (eval t.1.continuous t.2.1).symm
  exact (PolarPair.continuous_test_of_smooth S.open_N _ _ smooth sub).trans (eval ct cs)

private theorem label_slope : ∀ᵐ z ∂S.chartMeasure, P.slope (S.X z)=S.ω z.1 := by
  have labels : ∀ᵐ z ∂S.chartMeasure, z.1 ∈ S.Y :=
    (Measure.quasiMeasurePreserving_fst (μ := S.β) (ν := volume.restrict S.I)).ae S.β_carried
  have times : ∀ᵐ z ∂S.chartMeasure, z.2 ∈ S.I :=
    (Measure.quasiMeasurePreserving_snd (μ := S.β) (ν := volume.restrict S.I)).ae
      (ae_restrict_mem (show MeasurableSet S.I from isOpen_Ioo.measurableSet))
  filter_upwards [labels,times] with z hy hs
  rw [show S.X z=chartPoint P.w z.1 z.2 from S.X_physical hy z.2]
  change _=S.Y.indicator P.w z.1
  rw [indicator_of_mem hy]
  exact P.along _ (S.base_inside _ hy) _ (S.fit _ hy _ (Ioo_subset_Icc_self hs))
    (P.forward_line (S.base_inside _ hy) z.2)

/-- The singular and absolutely continuous Hessian entries satisfy the same
transport identity on every continuous compactly supported test in the box. -/
theorem represents (op : IsOpen Ω) (cv : ConvexOn ℝ Ω f) (H : Tensor 3) (hh : IsHessianOn H f P.O) :
    PolarPair.RepresentsHessian H S.N S.chartMeasure S.X
      (fun z => PolarPair.lifted (fun k => S.ω z.1 k) (S.E₀ z.1+z.2 • S.E₁ z.1)) := by
  constructor
  intro ζ ct cs sub i j
  let q (a : Fin 2) (i : Fin 3) := ChordHessianKernel.projectionEntry P a i
  let test (a b : Fin 2) (x : Space 3) := ζ x*(q a i x*q b j x)
  have support (a b) : tsupport (test a b) ⊆ S.N := tsupport_mul_subset_left.trans sub
  have compact (a b) : HasCompactSupport (test a b) := cs.mul_right
  have smooth (a b) : Continuous (test a b) := by
    apply continuous_of_tsupport
    intro x hx
    have n := P.openSet.mem_nhds (S.N_inside (support a b hx))
    exact ct.continuousAt.mul (((ChordHessianKernel.continuous_projectionEntry P a i).continuousAt n).mul
      ((ChordHessianKernel.continuous_projectionEntry P b j).continuousAt n))
  let term (a b : Fin 2) (z : Space 2 × ℝ) := test a b (S.X z)*S.C z a b
  have integrable (a b : Fin 2) : Integrable (term a b) S.chartMeasure := by
    have bb := (compact a b).exists_bound_of_continuous (smooth a b)
    simpa only [term,mul_comm,Function.comp_apply] using (S.C_integrable a b).mul_bdd
      ((smooth a b).measurable.comp S.X_measurable).aestronglyMeasurable (ae_of_all _ fun _ => bb.choose_spec _)
  have pointwise : (fun z => ∑ a, ∑ b, term a b z) =ᵐ[S.chartMeasure]
      (fun z => ζ (S.X z)*PolarPair.lifted (fun k => S.ω z.1 k) (S.E₀ z.1+z.2 • S.E₁ z.1) i j) := by
    filter_upwards [S.label_slope] with z hz
    unfold term test q ChordHessianKernel.projectionEntry
    rw [hz]
    simp only [PolarPair.lifted,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    dsimp only [C]
    ring
  have row (a : Fin 2) : Integrable (fun z => ∑ b, term a b z) S.chartMeasure := integrable_finsetSum _ (fun b _ => integrable a b)
  refine ⟨(integrable_finsetSum _ (fun a _ => row a)).congr pointwise,?_⟩
  rw [ChordHessianKernel.chord_horizontal_test P op cv H hh i j ζ ct cs (sub.trans S.N_inside),
    ← integral_congr_ae pointwise,integral_finsetSum _ (fun a _ => row a)]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => integrable a b)]
  exact Finset.sum_congr rfl fun b _ => S.horizontal_continuous op cv H hh a b (smooth a b) (compact a b) (support a b)

/-- Existence from the original chart geometry, together with a common conull
set for every interior height. -/
theorem exists_disintegration {Ω : Set (Space 3)} {f : Space 3 → ℝ} (P : ChordPatch Ω f)
    (op : IsOpen Ω) (cv : ConvexOn ℝ Ω f) (H : Tensor 3) (hh : IsHessianOn H f P.O) :
    ∃ S : Source P, S.β ≠ 0 ∧ (∀ᵐ y ∂S.β, y ∈ S.Y) ∧
      (∀ᵐ y ∂S.β, ∀ s ∈ S.I, (S.E₀ y+s • S.E₁ y).PosSemidef ∧ 0 < (S.E₀ y+s • S.E₁ y).trace) ∧
      PolarPair.RepresentsHessian H S.N S.chartMeasure S.X
        (fun z => PolarPair.lifted (fun k => S.ω z.1 k) (S.E₀ z.1+z.2 • S.E₁ z.1)) := by
  obtain ⟨S⟩ := exists_source P op cv
  exact ⟨S,S.β_ne_zero,S.β_carried,S.positive_pencil,S.represents op cv H hh⟩

end AFEquality.ConjugateHessianDisintegration.Source
