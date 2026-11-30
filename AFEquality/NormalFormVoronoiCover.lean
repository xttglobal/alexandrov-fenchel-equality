/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledQuadricProjective
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.Normed.Operator.Banach

/-! Compact subsets of three-space with empty interior admit fine finite
closed covers of multiplicity at most three. Squared-distance comparisons
are affine in the spatial variable. A small choice of weights rules out
four sites tying at any point of the compact set. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Metric Module
open scoped RealInnerProductSpace

private theorem interior_linear_image (L : Space 3 →ₗ[ℝ] (Fin 3 → ℝ)) {Y : Set (Space 3)}
    (empty : interior Y=∅) : interior (L '' Y)=∅ := by
  by_cases onto : Function.Surjective L
  · have dim : finrank ℝ (Space 3)=finrank ℝ (Fin 3 → ℝ) := by simp [finrank_euclideanSpace_fin]
    let E := LinearEquiv.ofBijective L ⟨(L.injective_iff_surjective_of_finrank_eq_finrank dim).mpr onto,onto⟩
    exact (E.toContinuousLinearEquiv.toHomeomorph.image_interior Y).symm.trans (by rw [empty,image_empty])
  · apply Set.not_nonempty_iff_eq_empty.mp
    intro h
    exact onto (LinearMap.range_eq_top.mp (L.range.eq_top_of_nonempty_interior'
      (h.mono (interior_mono (image_subset_range _ _)))))

private def weightDifference {I : Type*} (e : Fin 4 ↪ I) : (I → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.pi (fun i => (LinearMap.proj (e i.succ) : (I → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj (e 0))

private theorem weightDifference_onto {I : Type*} (e : Fin 4 ↪ I) : Function.Surjective (weightDifference e) := by
  classical
  intro y
  let f : Fin 4 → ℝ := Fin.cons 0 y
  let g := Function.extend e f (fun _ => 0)
  have back (i) : g (e i)=f i := e.injective.extend_apply _ _ _
  refine ⟨g,funext (fun i => ?_)⟩
  change g (e i.succ)-g (e 0)=y i
  simp [back,f]

private def siteDifference {I : Type*} (q : I → Space 3) (e : Fin 4 ↪ I) : Space 3 →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.pi (fun i => (2:ℝ) • ((innerSL ℝ (q (e i.succ))).toLinearMap-(innerSL ℝ (q (e 0))).toLinearMap))

/-- Arbitrarily small perturbations of the ordinary squared-distance
weights eliminate quadruple ties throughout any compact set of empty interior. -/
theorem generic_site_weights {I : Type*} [Fintype I] (q : I → Space 3) {Y : Set (Space 3)}
    (compact : IsCompact Y) (empty : interior Y=∅) {ε : ℝ} (pos : 0<ε) :
    ∃ w : I → ℝ, (∀ i, |w i-‖q i‖^2|<ε) ∧ ∀ x ∈ Y, ∀ e : Fin 4 ↪ I,
      ¬ ∀ i : Fin 3, w (e i.succ)-2*⟪q (e i.succ),x⟫=w (e 0)-2*⟪q (e 0),x⟫ := by
  classical
  let U (e : Fin 4 ↪ I) := weightDifference e ⁻¹' (siteDifference q e '' Y)ᶜ
  have openU e : IsOpen (U e) :=
    (compact.image (siteDifference q e).continuous_of_finiteDimensional).isClosed.isOpen_compl.preimage
      (weightDifference e).continuous_of_finiteDimensional
  have denseU e : Dense (U e) := (interior_eq_empty_iff_dense_compl.mp (interior_linear_image _ empty)).preimage
    ((weightDifference e).isOpenMap_of_finiteDimensional (weightDifference_onto e))
  have dense : Dense (⋂ e, U e) := dense_iInter_of_isOpen openU denseU
  let v := fun i => ‖q i‖^2
  obtain ⟨w,hb,ok⟩ := dense.inter_open_nonempty _ isOpen_ball (nonempty_ball.mpr pos : (ball v ε).Nonempty)
  refine ⟨w,?_,?_⟩
  · intro i
    exact (show |w i-v i|≤dist w v by simpa [Real.dist_eq] using dist_le_pi_dist w v i).trans_lt hb
  · intro x hx e all
    apply (mem_iInter.mp ok e)
    refine ⟨x,hx,funext fun i => ?_⟩
    change 2*(⟪q (e i.succ),x⟫-⟪q (e 0),x⟫)=w (e i.succ)-w (e 0)
    linarith [all i]

/-- Finite closed cover of prescribed radius and multiplicity at most
three, with each member centered at a point of the compact set. -/
theorem fine_closed_cover_of_empty_interior {Y : Set (Space 3)} (compact : IsCompact Y)
    (empty : interior Y=∅) {ε : ℝ} (pos : 0<ε) :
    ∃ (I : Finset (Space 3)) (C : I → Set (Space 3)), (∀ i : I, i.val ∈ Y) ∧
      (∀ i, IsClosed (C i) ∧ C i ⊆ Y ∩ ball i.val ε) ∧
      (∀ x ∈ Y, ∃ i, x ∈ C i) ∧
      ∀ x, ¬ ∃ e : Fin 4 ↪ I, ∀ k, x ∈ C (e k) := by
  classical
  obtain ⟨P,sub,fp,net⟩ := finite_approx_of_totallyBounded compact.totallyBounded (ε/2) (half_pos pos)
  let I := fp.toFinset
  have near (x : Space 3) (hx : x ∈ Y) : ∃ k : I, dist x k.val<ε/2 := by
    obtain ⟨y,yp,hy⟩ := mem_iUnion₂.mp (net hx)
    exact ⟨⟨y,fp.mem_toFinset.mpr yp⟩,hy⟩
  let q (i : I) := i.val
  obtain ⟨w,error,avoid⟩ := generic_site_weights q compact empty (ε:=ε^2/8) (by positivity)
  let c (i : I) (x : Space 3) := w i-2*⟪q i,x⟫
  let C (i : I) := Y ∩ ⋂ j : I, {x | c i x ≤ c j x}
  have cell (x : Space 3) (i : I) : x ∈ C i ↔ x ∈ Y ∧ ∀ j, c i x ≤ c j x := by simp [C]
  have cont (i : I) : Continuous (c i) := continuous_const.sub (continuous_const.mul (innerSL ℝ (q i)).continuous)
  refine ⟨I,C,fun i => sub (fp.mem_toFinset.mp i.property),fun i => ⟨compact.isClosed.inter
    (isClosed_iInter (fun j => isClosed_le (cont i) (cont j))),?_⟩,?_,?_⟩
  · intro x hx
    obtain ⟨inY,minimal⟩ := (cell x i).mp hx
    obtain ⟨k,close⟩ := near x inY
    refine ⟨inY,?_⟩
    change dist x (q i)<ε
    apply (sq_lt_sq₀ dist_nonneg pos.le).mp
    have small := (sq_lt_sq₀ dist_nonneg (half_pos pos).le).mpr close
    have choose : w i-2*⟪q i,x⟫ ≤ w k-2*⟪q k,x⟫ := minimal k
    have ei := (abs_lt.mp (error i)).1
    have ek := (abs_lt.mp (error k)).2
    change dist x (q k)^2 < (ε/2)^2 at small
    rw [dist_eq_norm,norm_sub_sq_real] at small ⊢
    nlinarith [sq_pos_of_pos pos,real_inner_comm x (q i),real_inner_comm x (q k)]
  · intro x hx
    obtain ⟨i,_⟩ := near x hx
    letI : Nonempty I := ⟨i⟩
    obtain ⟨j,hj⟩ := Finite.exists_min (fun j => c j x)
    exact ⟨j,(cell x j).mpr ⟨hx,hj⟩⟩
  · rintro x ⟨e,all⟩
    apply avoid x ((cell x _).mp (all 0)).1 e
    intro k
    exact (((cell x _).mp (all k.succ)).2 (e 0)).antisymm (((cell x _).mp (all 0)).2 (e k.succ))

end AFEquality.RuledQuadric
