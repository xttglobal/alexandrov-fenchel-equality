/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallCutFrame
import AFEquality.WallEdgeDensity

/-! Normal stress of a contact vessel at an arbitrarily oriented
supporting line. -/

noncomputable section
namespace AFEquality.Extrusion.WallCut
open Set MeasureTheory Filter Metric WallEdge WallLeaf MixedChartWindow
open scoped Topology RealInnerProductSpace

private theorem psd_coordinates (S : BilinearStress 2) (symm : ∀ v w, S v w = S w v)
    {A : Set (Space 2)} (pos : ∀ v, 0 ≤ S v v A) (p q : ℝ) :
    0 ≤ S (axis 0) (axis 0) A*p^2+2*S (axis 1) (axis 0) A*p*q+S (axis 1) (axis 1) A*q^2 := by
  have b := pos (p • axis 0 + q • axis 1)
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,_root_.add_apply,
    _root_.smul_apply,smul_eq_mul,symm (axis 0) (axis 1)] at b
  linarith only [b]

private theorem bilinear_normal_bound (S : BilinearStress 2) {O : Set (Space 2)} (op : IsOpen O)
    (here : (0:Space 2) ∈ O) (sym : ∀ v w, S v w = S w v)
    (positive : ∀ v A, MeasurableSet A → 0 ≤ S v v A)
    (div : ColumnDivergenceFree O (fun v w => S v w))
    (carried : ∀ i j : Fin 2, (S (axis i) (axis j)).restrict {x : Space 2 | 0 ≤ x 1} = S (axis i) (axis j)) :
    ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, S (axis 1) (axis 1) (ball 0 r) ≤ C*r^2 := by
  let T : Tensor 2 := fun i j => S (axis i) (axis j)
  have rows : DivergenceFreeOn T O := by
    intro i f hf
    have col := div f (hf.1.of_le (by decide)) hf.2.1 hf.2.2 i
    change (∑ j, ∫ᵛ x, partialD j f x ∂•(S (axis i) (axis j)))=0
    refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) col
    rw [sym (axis i) (axis j)]; rfl
  have psd : PlanarPSD T := fun A mA p q => psd_coordinates S sym (fun v => positive v A mA) p q
  obtain ⟨C,_,bound⟩ := normal_ball_quadratic T op rows psd here carried
  exact ⟨C,bound⟩

/-- The quadratic estimate in the original coordinates of the wall disc.
The carrier, the matrix positivity and the density used in the boundary
layer estimate are all obtained from the cut mixed Hessian. -/
theorem vessel_normal_bound (W : MixedChartWindow 3) (g u : W.Entry)
    {F : Set (Space 2)} (mF : MeasurableSet F) {c n : Space 2} (unit : ‖n‖=1)
    (side : ∀ z ∈ F, ⟪n,z⟫ ≤ ⟪n,c⟫) {D : Set (Space 3)} (od : IsOpen D)
    (inside : plane c ∈ D) (div : ColumnDivergenceFree D (vessel W g u F)) :
    ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, planarVessel W g u F n n (ball c r) ≤ C*r^2 := by
  let e := chordFrame c n
  let S := rotateStress e (planarVessel W g u F)
  let O := e ⁻¹' (plane ⁻¹' D)
  have symm (v w : Space 2) : S v w = S w v := congrArg
    (fun μ : SignedMeasure (Space 2) => μ.map e.symm)
    (planarVessel_symm W g u F (e.linearIsometryEquiv v) (e.linearIsometryEquiv w))
  have dv : ColumnDivergenceFree (plane ⁻¹' D) (fun a b => planarVessel W g u F a b) :=
    planar_divergence od (vessel W g u F) (fun _ _ => vessel_carried W g u mF _ _) div
  have positive (v : Space 2) (A : Set (Space 2)) (mA : MeasurableSet A) : 0 ≤ S v v A := by
    change 0 ≤ rotateStress e (planarVessel W g u F) v v A
    rw [rotated_apply e (planarVessel W g u F) v v mA]
    exact vessel_positive W g u mF (e.linearIsometryEquiv v)
      (show MeasurableSet (e '' A) from e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr mA)
  have origin : (0 : Space 2) ∈ O := by
    change plane (chordFrame c n 0) ∈ D
    rwa [chordFrame_zero]
  obtain ⟨C,bound⟩ := bilinear_normal_bound S ((od.preimage plane_embedding.continuous).preimage e.continuous)
    origin symm positive (divergence_frame e (planarVessel W g u F) dv)
    (fun i j => planarVessel_carried_in_frame W g u mF unit side (axis i) (axis j))
  refine ⟨C,bound.mono fun r hr => ?_⟩
  change rotateStress e _ (axis 1) (axis 1) (ball 0 r) ≤ _ at hr
  rw [rotated_apply _ _ _ _ isOpen_ball.measurableSet,show e '' ball 0 r = ball c r from
    (e.toIsometryEquiv.image_ball 0 r).trans (congrArg (fun x => ball x r) (chordFrame_zero ..)),
    show e.linearIsometryEquiv (axis 1) = -n from chordFrame_axis c n unit] at hr
  simpa only [map_neg,LinearMap.neg_apply,neg_neg] using hr

end AFEquality.Extrusion.WallCut
