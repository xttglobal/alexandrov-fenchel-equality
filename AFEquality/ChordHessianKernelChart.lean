/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChordHessianKernelWindow
import AFEquality.NullExtremeInteriorAffinity
import AFEquality.LocalChartRealization

/-! In the original coordinates, a two-sided chord patch
of a convex function annihilates its complete distributional Hessian. -/

noncomputable section
namespace AFEquality.ChordHessianKernel
open Set Filter MeasureTheory Metric Matrix WallEdge Extrusion NullExtremeInterior
open scoped Topology

variable {Ω : Set (Space 3)} {f : Space 3 → ℝ} (P : ChordPatch Ω f)

/-- Direction in the original coordinates, with its third coordinate normalized to one. -/
def chordDirection (x : Space 3) := atHeight (P.slope x) 1

set_option maxHeartbeats 1500000 in
theorem continuous_direction : ContinuousOn (chordDirection P) P.O := by
  have pair : ContinuousOn (fun z : Space 3 => (P.slope z,(1:ℝ))) P.O :=
    P.continuousSlope.prodMk continuousOn_const
  change ContinuousOn ((fun p : Space 2 × ℝ => atHeight p.1 p.2) ∘ fun z : Space 3 => (P.slope z,(1:ℝ))) P.O
  exact continuous_atHeight.comp_continuousOn pair

/-- A common two-sided interval for nearby base points of an affine chord field. -/
def LocallyAffine (O : Set (Space 3)) (f : Space 3 → ℝ) (D : Space 3 → Space 3) : Prop :=
  ∀ x ∈ O, ∃ V ∈ 𝓝 x, ∃ l > (0:ℝ), ∀ y ∈ V, ∀ t ∈ Ioo (-l) l,
    y + t • D y ∈ O ∧ y - t • D y ∈ O ∧ second f y (t • D y) = 0

private theorem local_convex_model (op : IsOpen Ω) (cv : ConvexOn ℝ Ω f)
    {O : Set (Space 3)} (openO : IsOpen O) (insideO : O ⊆ Ω)
    (D : Space 3 → Space 3) (affine : LocallyAffine O f D)
    {x : Space 3} (hx : x ∈ O) :
    ∃ U : Set (Space 3), IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ ∃ g : Space 3 → ℝ,
    ConvexOn ℝ univ g ∧ EqOn g f U ∧ ∃ l>(0:ℝ), ∀ y ∈ U, ∀ t ∈ Ioo (-l) l,
      second g y (t • D y) = 0 := by
  obtain ⟨r,rp,sub⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds (insideO hx))
  obtain ⟨B,below,agree⟩ := exists_body_chart_eqOn (0 : Fin 4) op
    (isCompact_closedBall x r) sub cv ⟨x,mem_closedBall_self rp.le⟩
  obtain ⟨V,hV,l,lp,aff⟩ := affine x hx
  let U := O ∩ (ball x r ∩ interior V)
  let g := chartFunction (0 : Fin 4) B
  have cg : ConvexOn ℝ univ g := convexOn_chartFunction 0 B
  have eq : EqOn g f U := fun y hy => agree (ball_subset_closedBall hy.2.1)
  refine ⟨U,openO.inter (isOpen_ball.inter isOpen_interior),
    ⟨hx,mem_ball_self rp,mem_interior_iff_mem_nhds.mpr hV⟩,inter_subset_left,g,cg,eq,l,lp,?_⟩
  intro y hy t ht
  obtain ⟨plus,minus,zero⟩ := aff y (interior_subset hy.2.2) t ht
  apply le_antisymm _ (second_nonneg cg _ _)
  have h₁ : g (y+t • D y) ≤ f (y+t • D y) := below _ (insideO plus)
  have h₂ : g (y-t • D y) ≤ f (y-t • D y) := below _ (insideO minus)
  rw [second,eq hy]
  unfold second at zero
  linarith only [h₁,h₂,zero]

/-- The direction need only be continuous on the open chart. The convex
function may be defined locally and need not have a gradient on the chord. -/
theorem kernel_on_chords (op : IsOpen Ω) (cv : ConvexOn ℝ Ω f)
    {O : Set (Space 3)} (openO : IsOpen O) (insideO : O ⊆ Ω)
    (D : Space 3 → Space 3) (cd : ContinuousOn D O) (affine : LocallyAffine O f D)
    (H : Tensor 3) (hf : IsHessianOn H f O) :
    ∀ᵐ x ∂(control H).restrict O, density H x *ᵥ (fun j => D x j) = 0 := by
  apply ae_of_ae_neighborhood
  intro x hx
  obtain ⟨U,uo,ux,sub,g,cg,eq,l,lp,flat⟩ := local_convex_model op cv openO insideO D affine hx
  refine ⟨U,uo.mem_nhds ux,kernel_window H uo _ (cd.mono sub) cg ?_ lp flat⟩
  intro i j ζ h
  rw [hf i j ζ ⟨h.1,h.2.1,h.2.2.trans sub⟩]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ U
  · rw [eq hz]
  · have outside : z ∉ tsupport (partialD i (partialD j ζ)) := fun h' => hz (((h.partialD j).partialD i).2.2 h')
    simp [image_eq_zero_of_notMem_tsupport outside]

/-- The dominating measure is the sum of all nine total variations. -/
theorem chord_kernel (op : IsOpen Ω) (cv : ConvexOn ℝ Ω f) (H : Tensor 3)
    (hf : IsHessianOn H f P.O) :
    ∀ᵐ x ∂(control H).restrict P.O, density H x *ᵥ (fun j => chordDirection P x j) = 0 := by
  apply kernel_on_chords op cv P.openSet P.inside _ (continuous_direction P) _ H hf
  intro x hx
  obtain ⟨V,hV,l,lp,aff⟩ := P.uniform_two_sided_affinity op cv hx
  refine ⟨V,hV,l,lp,fun y hy t ht => ?_⟩
  obtain ⟨plus,minus,zero⟩ := aff y hy t ht
  exact ⟨plus,minus,sub_eq_zero.mpr zero⟩

theorem chord_action (op : IsOpen Ω) (cv : ConvexOn ℝ Ω f) (H : Tensor 3)
    (hf : IsHessianOn H f P.O) (i : Fin 3) (ζ : Space 3 → ℝ) (ct : Continuous ζ)
    (cs : HasCompactSupport ζ) (sub : tsupport ζ ⊆ P.O) :
    ∑ j, (∫ᵛ x, ζ x*chordDirection P x j ∂•(H i j)) = 0 := by
  have bound (j : Fin 3) : BoundedBorel (fun x => ζ x*chordDirection P x j) := by
    apply bounded_test _ cs.mul_right
    apply continuous_of_tsupport
    intro x hx
    have ho := sub (tsupport_mul_subset_left hx)
    exact ct.continuousAt.mul ((PiLp.continuous_apply 2 _ j).continuousAt.comp
      ((continuous_direction P).continuousAt (P.openSet.mem_nhds ho)))
  simp_rw [← integral_density H i _ (bound _)]
  rw [← integral_finsetSum _ (fun j _ => ((bound j).mul (density_bounded H i j)).integrable _)]
  apply integral_eq_zero_of_ae
  filter_upwards [(ae_restrict_iff' P.openSet.measurableSet).mp (chord_kernel P op cv H hf)] with x hk
  by_cases hx : x ∈ P.O
  · have row := congrFun (hk hx) i
    change ∑ j, density H x i j*chordDirection P x j = 0 at row
    calc
      _ = ζ x * ∑ j, density H x i j*chordDirection P x j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [row,mul_zero]
  · simp [image_eq_zero_of_notMem_tsupport (fun h => hx (sub h))]

theorem chord_matrix (op : IsOpen Ω) (cv : ConvexOn ℝ Ω f) (H : Tensor 3)
    (hf : IsHessianOn H f P.O) : ∀ᵐ x ∂(control H).restrict P.O,
      let A := PolarPair.projection (fun k => P.slope x k)
      density H x = Aᵀ * ChordHessianKernel.horizontal (density H x) * A := by
  filter_upwards [density_symm H P.openSet hf,chord_kernel P op cv H hf] with x hs hk
  apply reconstruct _ _ hs
  have coords : (fun j => chordDirection P x j) = PolarPair.direction (fun k => P.slope x k) := by
    funext j; fin_cases j <;> simp [chordDirection,atHeight,PolarPair.direction]
  exact coords ▸ hk

theorem chord_reconstruction (op : IsOpen Ω) (cv : ConvexOn ℝ Ω f) (H : Tensor 3)
    (hf : IsHessianOn H f P.O) (i j : Fin 3) :
    (H i j).restrict P.O = ((control H).restrict P.O).withDensityᵥ (fun x =>
      let A := PolarPair.projection (fun k => P.slope x k)
      (Aᵀ * ChordHessianKernel.horizontal (density H x) * A) i j) := by
  have rep (a b : Fin 3) : (H a b).restrict P.O =
      ((control H).restrict P.O).withDensityᵥ (fun x => density H x a b) := by
    ext T mt
    rw [VectorMeasure.restrict_apply _ P.openSet.measurableSet mt]
    conv_lhs => rw [density_rep H a b]
    have ig := (density_bounded H a b).integrable (control H)
    rw [withDensityᵥ_apply ig (mt.inter P.openSet.measurableSet),withDensityᵥ_apply ig.integrableOn mt,Measure.restrict_restrict mt]
  refine (rep i j).trans (WithDensityᵥEq.congr_ae ?_)
  filter_upwards [chord_matrix P op cv H hf] with x eq
  exact congrArg (fun A : PolarPair.Mat 3 => A i j) eq

end AFEquality.ChordHessianKernel
