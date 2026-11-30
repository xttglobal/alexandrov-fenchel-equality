/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolarPairAnnihilationTransverse
import AFEquality.PolarPairAnnihilationBending
import AFEquality.ConvexChartRegularization

/-! The transverse pair-stress formula with a possibly singular partner
bend, in the affine Hessian pencil chart. -/

noncomputable section
namespace AFEquality.Extrusion.PolarPair
open Set Filter MeasureTheory Matrix MixedChartWindow WallEdge NullExtremeInterior
open scoped ContDiff Topology
variable {Y : Type*} [MeasurableSpace Y]

theorem transverse_pair_of_pencil
    (β : Measure Y) [SFinite β] (I : Set ℝ) (b : Y → Space 3) (labelSlope : Y → Vec 2) (A B : Y → Mat 2)
    (W : MixedChartWindow 3) (i : Fin 4) (f g : W.Entry) (H : Tensor 3)
    {O : Set (Space 3)} (op : IsOpen O) (sub : O ⊆ interior W.region) (hess : IsHessianOn H f.val O)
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
    (loc : ∀ y s, s ∈ tsupport (chordTest b labelSlope A B ζ a c y) → chordPoint b labelSlope (y,s) ∈ W.domain)
    (G : ℕ → W.Entry) (smooth : ∀ n, ContDiff ℝ ∞ (G n).val)
    (approx : TendstoLocallyUniformlyOn (fun n => (G n).val) g.val atTop W.domain)
    (M : ℝ) (bound : ∀ n y s, s ∈ tsupport (chordTest b labelSlope A B ζ a c y) →
      ‖(G n).val (chordPoint b labelSlope (y,s))‖ ≤ M)
    (int : Integrable (fun y => M * ∫ s, ‖deriv (deriv (chordTest b labelSlope A B ζ a c y)) s‖) β) :
    stressTest W i (Fin.cons g (fun _ => f)) (transverseTest ζ w a c) =
      ∫ y, ∫ s, chordTest b labelSlope A B ζ a c y s ∂(k y) ∂β := by
  let T := transverseTest ζ w a c
  let h := chordTest b labelSlope A B ζ a c
  let K := fun (n : ℕ) (y : Y) (s : ℝ) => (G n).val (chordPoint b labelSlope (y,s))
  have ck (n y) : ContDiff ℝ ∞ (K n y) := by
    change ContDiff ℝ ∞ (fun s : ℝ => (G n).val (b y + s • chordVector (labelSlope y)))
    exact (smooth n).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have id (n : ℕ) (z : Y × ℝ) :
      ζ (chordPoint b labelSlope z) * pencil A B z a c * form (hessMatrix (G n).val (chordPoint b labelSlope z))
        (direction (labelSlope z.1)) (direction (labelSlope z.1)) / 6 = h z.1 z.2 * deriv (deriv (K n z.1)) z.2 := by
    have se := line_second (G n).val ((smooth n).of_le (by decide))
      (b z.1) (chordVector (labelSlope z.1)) z.2
    have along : form (hessMatrix (G n).val (chordPoint b labelSlope z))
        (direction (labelSlope z.1)) (direction (labelSlope z.1)) = deriv (deriv (K n z.1)) z.2 :=
      (hessMatrix_direction (G n).val (chordPoint b labelSlope z) (chordVector (labelSlope z.1))).trans se.symm
    rw [along]
    dsimp only [h,chordTest]
    ring
  have each (n : ℕ) := rep.transverse_smooth sym W i f (G n) ((smooth n).of_le (by decide))
    op sub hess w label ζ a c test.2.1 test.2.2 ct
  simp only at each
  simp_rw [id] at each
  have smooth_eq (n : ℕ) : stressTest W i (Fin.cons (G n) (fun _ => f)) T =
      ∫ y, ∫ s in I, h y s * deriv (deriv (K n y)) s ∂volume ∂β :=
    (each n).2.trans (integral_prod _ (each n).1)
  have weak := stress_matrix_tendsto W i (fun n => Fin.cons (G n) (fun _ : Fin 1 => f))
    (Fin.cons g (fun _ => f)) (fun j => Fin.cases approx (fun _ => by
      apply Metric.tendstoLocallyUniformlyOn_iff.mpr
      intro ε pos x _
      exact ⟨univ,Filter.univ_mem,Eventually.of_forall fun _ _ _ => by simpa using pos⟩) j)
    T ct (fun _ _ => tsupport_mul_subset_left.trans (tsupport_mul_subset_left.trans (test.2.2.trans sub)))
  have fibers := integrated_chordwise_limit β I k _ K h bend ck
    (chordTest_smooth b labelSlope A B test.1 a c) compact inside M bound
    (fun y s hs => approx.tendsto_at (loc y s hs)) (fun n => (each n).1.1.integral_prod_right') int
  exact tendsto_nhds_unique (weak.congr smooth_eq) fibers

end AFEquality.Extrusion.PolarPair
