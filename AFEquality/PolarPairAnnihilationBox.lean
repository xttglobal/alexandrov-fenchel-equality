/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolarPairAnnihilationLocal
import AFEquality.PolarPairAnnihilationBounds
import AFEquality.PolarPairAnnihilationChords

/-! The full transverse pair-stress measure on a strict bounded conjugate
box. The bending measure is constructed from the original partner. -/

noncomputable section
namespace AFEquality.Extrusion.PolarPair
open Set MeasureTheory Matrix MixedChartWindow WallEdge NullExtremeInterior
open scoped ContDiff Topology NNReal ENNReal
variable {Y : Type*} [MeasurableSpace Y]

theorem exists_transverse_pair (β : Measure Y) [IsFiniteMeasure β] {l r : ℝ} (lt : l < r)
    (b : Y → Space 3) (labelSlope : Y → Vec 2) (mb : Measurable b) (md : Measurable (fun y => chordVector (labelSlope y)))
    (A B : Y → Mat 2) (ma : ∀ a c, Measurable (fun y => A y a c)) (mk : ∀ a c, Measurable (fun y => B y a c))
    (D : ℝ) (dpos : 0 ≤ D) (bounded : ∀ y, ‖chordVector (labelSlope y)‖ ≤ D)
    (ia : ∀ a c, Integrable (fun y => A y a c) β) (ib : ∀ a c, Integrable (fun y => B y a c) β)
    (W : MixedChartWindow 3) (i : Fin 4) (f g : W.Entry) (H : Tensor 3)
    {O : Set (Space 3)} (op : IsOpen O) (sub : O ⊆ interior W.region) (hess : IsHessianOn H f.val O)
    (box : ∀ y s, s ∈ Ioo l r → chordPoint b labelSlope (y,s) ∈ W.region)
    (height : ∀ y s, chordPoint b labelSlope (y,s) ∈ O → s ∈ Ioo l r)
    (rep : RepresentsHessian H O (β.prod (volume.restrict (Ioo l r))) (chordPoint b labelSlope)
      (fun z => lifted (labelSlope z.1) (pencil A B z)))
    (sym : ∀ᵐ z ∂β.prod (volume.restrict (Ioo l r)), (lifted (labelSlope z.1) (pencil A B z))ᵀ =
      lifted (labelSlope z.1) (pencil A B z))
    (w : Space 3 → Vec 2) (cw : ContinuousOn w O)
    (label : ∀ᵐ z ∂β.prod (volume.restrict (Ioo l r)), w (chordPoint b labelSlope z) = labelSlope z.1) :
    ∃ k : Y → Measure ℝ, Measurable k ∧ (∃ K : ℝ≥0, ∀ y, k y univ ≤ K) ∧
      (∀ y, IsFiniteMeasure (k y) ∧ IsBendOn (fun s => g.val (chordPoint b labelSlope (y,s))) (Ioo l r) (k y)) ∧
      ∀ (ζ : Space 3 → ℝ), TestOn O ζ → ∀ a c : Fin 2,
        stressTest W i (Fin.cons g (fun _ => f)) (transverseTest ζ w a c) =
          ∫ y, ∫ s, ζ (chordPoint b labelSlope (y,s)) * (A y a c+s*B y a c)/6 ∂(k y) ∂β := by
  obtain ⟨k,meas,kBound,bend⟩ := exists_chord_bend W i g l r lt b (fun y => chordVector (labelSlope y)) mb md D dpos bounded box
  refine ⟨k,meas,kBound,bend,fun ζ test a c => ?_⟩
  have inside (y : Y) : tsupport (chordTest b labelSlope A B ζ a c y) ⊆ Ioo l r := by
    intro s hs
    have cl : Continuous (fun s : ℝ => b y+s • chordVector (labelSlope y)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have small : tsupport (chordTest b labelSlope A B ζ a c y) ⊆
        tsupport (ζ ∘ fun s : ℝ => b y+s • chordVector (labelSlope y)) := by
      apply closure_mono
      intro t ht hz
      apply ht
      change ζ (b y + t • chordVector (labelSlope y)) * pencil A B (y,t) a c / 6 = 0
      change ζ (b y + t • chordVector (labelSlope y)) = 0 at hz
      rw [hz,zero_mul,zero_div]
    exact height y s (test.2.2 (tsupport_comp_subset_preimage ζ cl (small hs)))
  have comp (y : Y) : HasCompactSupport (chordTest b labelSlope A B ζ a c y) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) ((inside y).trans Ioo_subset_Icc_self)
  have rad (s : ℝ) (hs : s ∈ Ioo l r) : |s| ≤ max |l| |r| := by
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith [neg_le_abs l,le_max_left |l| |r|,hs.1]
    · exact hs.2.le.trans ((le_abs_self _).trans (le_max_right ..))
  have dom := chordTest_integrable β (Ioo l r) measurableSet_Ioo (by simp [Real.volume_Ioo])
    b labelSlope A B test.1 a c md mb (ma a c) (mk a c) inside W box _ ((abs_nonneg l).trans (le_max_left ..))
    rad D dpos bounded (ia a c) (ib a c)
  exact transverse_pair β (Ioo l r) b labelSlope A B W i f g H op sub hess box rep sym w label k
    (fun y => (bend y).2) ζ test a c (transverseTest_continuous op test.1.continuous test.2.2 cw a c) comp inside dom

end AFEquality.Extrusion.PolarPair
