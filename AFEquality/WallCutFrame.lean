/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallCutVessel
import AFEquality.WallLeafPlanarFrame
import AFEquality.WallLeafIsometry

/-! Coordinate frames for the moving boundary lines of a wall. -/

noncomputable section
namespace AFEquality.Extrusion.WallCut
open Set MeasureTheory WallLeaf MixedChartWindow Metric
open scoped RealInnerProductSpace

abbrev BilinearStress (n : ℕ) := Space n →ₗ[ℝ] Space n →ₗ[ℝ] SignedMeasure (Space n)

def planarVessel (W : MixedChartWindow 3) (g u : W.Entry) (F : Set (Space 2)) : BilinearStress 2 :=
  ((W.mixedHessianTensor 0 (Fin.cons g (fun _ => u))).compl₁₂ plane plane).compr₂
    ((VectorMeasure.mapₗ projection).comp (VectorMeasure.restrictₗ (plane '' F)))

def rotateStress {n : ℕ} (e : Space n ≃ᵃⁱ[ℝ] Space n) (T : BilinearStress n) : BilinearStress n :=
  (T.compl₁₂ e.linearIsometryEquiv.toLinearEquiv.toLinearMap
    e.linearIsometryEquiv.toLinearEquiv.toLinearMap).compr₂ (VectorMeasure.mapₗ e.symm)

theorem rotated_apply {n : ℕ} (e : Space n ≃ᵃⁱ[ℝ] Space n) (T : BilinearStress n)
    (v w : Space n) {A : Set (Space n)} (mA : MeasurableSet A) :
    rotateStress e T v w A = T (e.linearIsometryEquiv v) (e.linearIsometryEquiv w) (e '' A) := by
  change ((T _ _).map e.symm) A = _
  rw [VectorMeasure.map_apply _ e.symm.continuous.measurable mA]
  exact congrArg _ (e.toHomeomorph.image_eq_preimage_symm A).symm

theorem rotate_back {n : ℕ} (e : Space n ≃ᵃⁱ[ℝ] Space n) (T : BilinearStress n) (v w : Space n) :
    rotateStress e.symm (rotateStress e T) v w = T v w := by
  ext A mA
  have ms : MeasurableSet (e.symm '' A) := e.symm.toHomeomorph.measurableEmbedding.measurableSet_image.mpr mA
  rw [rotated_apply _ _ _ _ mA,rotated_apply e T _ _ ms]
  change T (e.linearIsometryEquiv (e.linearIsometryEquiv.symm v))
    (e.linearIsometryEquiv (e.linearIsometryEquiv.symm w)) _ = _
  simp [Set.image_image,Function.comp_def]

theorem rotate_divergence_iff {n : ℕ} (e : Space n ≃ᵃⁱ[ℝ] Space n) (T : BilinearStress n)
    {O : Set (Space n)} : ColumnDivergenceFree (e ⁻¹' O) (fun v w => rotateStress e T v w) ↔
      ColumnDivergenceFree O (fun v w => T v w) := by
  refine ⟨fun h => ?_,divergence_frame e T⟩
  have back := divergence_frame e.symm (rotateStress e T) h
  change ColumnDivergenceFree (e.symm ⁻¹' (e ⁻¹' O)) (fun v w => rotateStress e.symm (rotateStress e T) v w) at back
  have eq : e.symm ⁻¹' (e ⁻¹' O) = O := by ext; simp
  simpa only [eq,rotate_back] using back

/-- The origin is the boundary point, and the second coordinate axis
points into the supporting half-plane of the flat. -/
def chordFrame (c n : Space 2) : Space 2 ≃ᵃⁱ[ℝ] Space 2 :=
  let R := Submodule.reflection (ℝ ∙ (WallEdge.axis (1 : Fin 2) - (-n)))ᗮ
  R.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ c)

theorem chordFrame_zero (c n : Space 2) : chordFrame c n 0 = c := by simp [chordFrame]

theorem chordFrame_axis (c n : Space 2) (unit : ‖n‖ = 1) :
    (chordFrame c n).linearIsometryEquiv (WallEdge.axis 1) = -n := by
  apply Submodule.reflection_sub
  simp [WallEdge.axis,EuclideanSpace.norm_single,unit]

theorem chordFrame_height (c n : Space 2) (unit : ‖n‖ = 1) (x : Space 2) :
    ⟪n,c⟫ - ⟪n,chordFrame c n x⟫ = x 1 := by
  let e := chordFrame c n
  have d : e.linearIsometryEquiv x = e x-c := by
    simpa [e,chordFrame_zero] using e.map_vsub x 0
  have id := e.linearIsometryEquiv.inner_map_map (WallEdge.axis 1) x
  rw [show e.linearIsometryEquiv (WallEdge.axis 1) = -n from chordFrame_axis c n unit,d,
    inner_neg_left,inner_sub_right] at id
  simp [WallEdge.axis,EuclideanSpace.inner_single_left] at id
  change ⟪n,c⟫-⟪n,e x⟫=_
  linarith only [id]

theorem planarVessel_rotated_apply (W : MixedChartWindow 3) (g u : W.Entry)
    {F : Set (Space 2)} (mF : MeasurableSet F) (e : Space 2 ≃ᵃⁱ[ℝ] Space 2) (v w : Space 2)
    {A : Set (Space 2)} (mA : MeasurableSet A) :
    rotateStress e (planarVessel W g u F) v w A =
      W.mixedHessianTensor 0 (Fin.cons g (fun _ => u)) (plane (e.linearIsometryEquiv v))
        (plane (e.linearIsometryEquiv w)) (plane '' (e '' A ∩ F)) := by
  rw [rotated_apply _ _ _ _ mA]
  exact planar_vessel_apply W g u mF _ _ (e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr mA)

theorem planarVessel_symm (W : MixedChartWindow 3) (g u : W.Entry) (F : Set (Space 2)) (v w : Space 2) :
    planarVessel W g u F v w = planarVessel W g u F w v := by
  change (((W.mixedHessianTensor 0 _ (plane v) (plane w)).restrict _).map _) = _
  rw [W.mixedHessianTensor_symm]; rfl

theorem planarVessel_carried_in_frame (W : MixedChartWindow 3) (g u : W.Entry)
    {F : Set (Space 2)} (mF : MeasurableSet F) {c n : Space 2} (unit : ‖n‖=1)
    (side : ∀ z ∈ F, ⟪n,z⟫ ≤ ⟪n,c⟫) (v w : Space 2) :
    let T := rotateStress (chordFrame c n) (planarVessel W g u F)
    (T v w).restrict {x : Space 2 | 0 ≤ x 1} = T v w := by
  intro T
  let e := chordFrame c n
  let H := {x : Space 2 | 0 ≤ x 1}
  have mh : MeasurableSet H := measurableSet_le measurable_const
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  ext A ma
  rw [VectorMeasure.restrict_apply _ mh ma]
  change rotateStress e _ v w (A ∩ H) = rotateStress e _ v w A
  rw [planarVessel_rotated_apply W g u mF e v w (ma.inter mh),planarVessel_rotated_apply W g u mF e v w ma]
  suffices e '' (A ∩ H) ∩ F = e '' A ∩ F by rw [this]
  apply Subset.antisymm
  · exact inter_subset_inter_left _ (image_mono inter_subset_left)
  · rintro z ⟨⟨x,ax,rfl⟩,fx⟩
    exact ⟨⟨x,⟨ax,show 0 ≤ x 1 by rw [← chordFrame_height c n unit]; exact sub_nonneg.mpr (side _ fx)⟩,rfl⟩,fx⟩

end AFEquality.Extrusion.WallCut
