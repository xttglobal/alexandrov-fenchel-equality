/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BlockProjectionContinuity

/-! Uniform convergence and bounded convex-body representatives for the block projections. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory Filter Metric
open scoped Topology RealInnerProductSpace
variable {q m : ℕ}

/-- Every class modulo linear functions has a canonical representative obtained by
subtracting its orthogonal projection onto linear functions in spherical L². -/
def centeredClass (m : ℕ) : ShapeQuotient (m+1) →ₗ[ℝ] C(Sphere (m+2),ℝ) :=
  (LinearMap.ker (shapeTests (m+1))).liftQ
    ((sphereCenter (m+2)).toLinearMap.comp (differenceSpace (m+2)).subtype) (by
      intro f hf
      obtain ⟨v,eq⟩ := (kernel_shapeTests f).mp hf
      change sphereCenter (m+2) f.val = 0
      rw [show f.val = sphereLinear (m+2) v from ContinuousMap.ext eq,sphereCenter_linear])

@[simp] theorem centeredClass_mk (p : differenceSpace (m+2)) :
    centeredClass m ((LinearMap.ker (shapeTests (m+1))).mkQ p) = sphereCenter (m+2) p.val := rfl

private theorem bounded_centered_difference (U W : ℕ → Body (m+2)) (R : ℝ)
    (hu : ∀ j, (U j : Set (Space (m+2))) ⊆ closedBall 0 R)
    (hw : ∀ j, (W j : Set (Space (m+2))) ⊆ closedBall 0 R) :
    ∃ (T : ℝ) (X Y : ℕ → Body (m+2)), ∀ j,
      (X j : Set (Space (m+2))) ⊆ closedBall 0 T ∧ (Y j : Set (Space (m+2))) ⊆ closedBall 0 T ∧
      sphereCenter (m+2) (asDifference (U j) (W j)).val = (asDifference (X j) (Y j)).val := by
  let F := {K : Body (m+2) | (K : Set (Space (m+2))) ⊆ closedBall 0 R}
  let v := fun p : Body (m+2) × Body (m+2) => centeringVector (m+2) (sphereSupport p.1 - sphereSupport p.2)
  have cv : Continuous v := (centeringVector (m+2)).continuous.comp
    (((lipschitz_sphereSupport _).continuous.comp continuous_fst).sub
      ((lipschitz_sphereSupport _).continuous.comp continuous_snd))
  have comp : IsCompact F := isCompact_bodies_subset (isCompact_closedBall _ _)
  obtain ⟨M,hM,cBound⟩ := ((comp.prod comp).image cv).isBounded.exists_pos_norm_le
  have bound (j) : ‖v (U j,W j)‖ ≤ M := cBound _ (mem_image_of_mem v (show (U j,W j) ∈ F ×ˢ F from ⟨hu j,hw j⟩))
  refine ⟨R+M,U,fun j => W j + pointBody (v (U j,W j)),fun j => ⟨?_,?_,?_⟩⟩
  · exact (hu j).trans (closedBall_subset_closedBall (by linarith))
  · rintro _ ⟨x,hx,z,hz,rfl⟩
    obtain rfl : z = v (U j,W j) := hz
    exact mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans
      (add_le_add (mem_closedBall_zero_iff.mp (hw j hx)) (bound j)))
  · ext u
    change (h (U j) u.val - h (W j) u.val) - ⟪u.val,v (U j,W j)⟫ =
      h (U j) u.val - h (W j+pointBody (v (U j,W j))) u.val
    rw [h_add,h_point]; ring

/-- For convergent exterior tuples and uniformly convergent support
differences with both constituent bodies in a common body, the L²-centered normalized
projections converge uniformly. All their centered representatives are differences of
supports of bodies in one fixed intrinsic ball. -/
theorem continuous_centered_block_projection (S : Submodule ℝ (Space (q+(m+1)+1)))
    (s : Module.finrank ℝ S = m+2) (c : Module.finrank ℝ Sᗮ = q)
    {Bs : ℕ → Fin q → Body (q+(m+1)+1)} {B : Fin q → Body (q+(m+1)+1)} (hb : Tendsto Bs atTop (𝓝 B))
    (gs : ∀ j, 0 < blockNormalization S c (Bs j)) (hg : 0 < blockNormalization S c B)
    (K L : ℕ → Body (q+(m+1)+1)) (H : Body (q+(m+1)+1)) (hK : ∀ j, K j ≤ H) (hL : ∀ j, L j ≤ H)
    (f : differenceSpace (q+(m+1)+1))
    (hf : Tendsto (fun j => (asDifference (K j) (L j)).val) atTop (𝓝 f.val)) :
    let fjs := fun j => centeredClass m (blockProjection S s c (Bs j) (gs j) (asDifference (K j) (L j)))
    Tendsto fjs atTop (𝓝 (centeredClass m (blockProjection S s c B hg f))) ∧
      ∃ (T : ℝ) (X Y : ℕ → Body (m+2)), ∀ j,
        (X j : Set (Space (m+2))) ⊆ closedBall 0 T ∧ (Y j : Set (Space (m+2))) ⊆ closedBall 0 T ∧
        fjs j = (asDifference (X j) (Y j)).val := by
  have gc := ((continuous_blockNormalization S c).tendsto B).comp hb
  obtain ⟨U,rU,ug⟩ := bounded_composite_representatives S s c hb gs hg gc K H hK
  obtain ⟨W,rW,wg⟩ := bounded_composite_representatives S s c hb gs hg gc L H hL
  let R := max rU rW
  have hu j : (U j : Set (Space (m+2))) ⊆ closedBall 0 R :=
    (ug j).2.1.trans (closedBall_subset_closedBall (le_max_left ..))
  have hw j : (W j : Set (Space (m+2))) ⊆ closedBall 0 R :=
    (wg j).2.1.trans (closedBall_subset_closedBall (le_max_right ..))
  have rep j : blockProjection S s c (Bs j) (gs j) (asDifference (K j) (L j)) =
      (LinearMap.ker (shapeTests (m+1))).mkQ (asDifference (U j) (W j)) := by
    apply (blockProjection_eq_iff ..).mpr
    intro A
    rw [blockTrace_apply]
    let κ := mixedAreaMeasure A
    let μ := mixedAreaMeasure (Fin.append (Bs j) (includeBody S s ∘ A))
    let a := ((q+(m+1)).factorial:ℝ) / (((m+1).factorial:ℝ) * blockNormalization S c (Bs j))
    change a * (sphereIntegralMap μ (sphereSupport (K j)-sphereSupport (L j))) =
      sphereIntegralMap κ (sphereSupport (U j)-sphereSupport (W j))
    rw [map_sub,map_sub]
    change a * (supportMean μ (K j) - supportMean μ (L j)) = supportMean κ (U j)-supportMean κ (W j)
    rw [(ug j).2.2 A,(wg j).2.2 A,mul_sub]
  obtain ⟨p,hp⟩ := (LinearMap.ker (shapeTests (m+1))).mkQ_surjective (blockProjection S s c B hg f)
  have limit := compact_projection_limit S s c hb gs hg gc hf U W R hu hw rep p hp.symm
  dsimp only
  constructor
  · simpa only [rep,← hp,centeredClass_mk] using limit
  · obtain ⟨T,X,Y,all⟩ := bounded_centered_difference U W R hu hw
    exact ⟨T,X,Y,fun j => ⟨(all j).1,(all j).2.1,by rw [rep,centeredClass_mk,(all j).2.2]⟩⟩

end AFEquality.SubspaceProduct
