/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! Subgradients of finite convex functions. -/

noncomputable section
namespace AFEquality
open Set Filter Metric
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The subgradients at a point, expressed as linear functionals in the given chart. -/
def subgradOn (Ω : Set E) (φ : E → ℝ) (x : E) : Set (E →L[ℝ] ℝ) :=
  {p | ∀ y ∈ Ω, φ x + p (y-x) ≤ φ y}

/-- Directions of symmetric affine segments through a point, expressed by the
midpoint equality for a convex function. -/
def symmetricFlatDirections {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : V → ℝ) (x : V) : Set V :=
  {v | ∃ s : ℝ, 0 < s ∧ φ (x+s • v)+φ (x-s • v) = 2*φ x}

theorem convex_subgradOn (Ω : Set E) (φ : E → ℝ) (x : E) : Convex ℝ (subgradOn Ω φ x) := by
  intro p hp q hq a b ha hb he y hy
  have h₁ := mul_le_mul_of_nonneg_left (hp y hy) ha
  have h₂ := mul_le_mul_of_nonneg_left (hq y hy) hb
  change φ x + (a*p (y-x)+b*q (y-x)) ≤ φ y
  nlinarith only [h₁,h₂,congrArg (fun z : ℝ => z*φ x) he,congrArg (fun z : ℝ => z*φ y) he]

theorem subgradOn_nonempty {Ω : Set E} (ho : IsOpen Ω) {φ : E → ℝ} (hc : ConvexOn ℝ Ω φ)
    {x : E} (hx : x ∈ Ω) : (subgradOn Ω φ x).Nonempty := by
  let H := {z : E × ℝ | z.1 ∈ Ω ∧ φ z.1 < z.2}
  have oH : IsOpen H := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hf := ((hc.continuousOn ho).continuousAt (ho.mem_nhds hz.1)).comp
      (continuous_fst.continuousAt (x := z))
    exact inter_mem ((ho.preimage continuous_fst).mem_nhds hz.1)
      (hf.eventually_lt continuous_snd.continuousAt hz.2)
  obtain ⟨F,hF⟩ := geometric_hahn_banach_point_open hc.convex_strict_epigraph oH
    (show (x,φ x) ∉ H from fun h => h.2.false)
  let A := F.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let t := F (0,1)
  have split (y : E) (r : ℝ) : F (y,r) = A y + r*t := by
    have H : (y,r) = (y,0) + r • (0,1) := by simp
    rw [H,map_add,map_smul]
    rfl
  have ht : 0 < t := by
    have h := hF (x,φ x+1) ⟨hx,lt_add_one _⟩
    simp only [split,add_mul,one_mul] at h
    linarith
  refine ⟨(-t⁻¹) • A,?_⟩
  intro y hy
  have bound : A x + φ x*t ≤ A y + φ y*t := by
    have all : ∀ᶠ s : ℝ in 𝓝[>] (φ y), A x + φ x*t ≤ A y + s*t := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (φ y))] with s hs
      simpa only [split] using (hF (y,s) ⟨hy,hs⟩).le
    exact le_of_tendsto_of_tendsto tendsto_const_nhds
      ((continuous_const.add (continuous_id.mul continuous_const)).continuousWithinAt) all
  change φ x + -t⁻¹ * A (y-x) ≤ φ y
  apply (mul_le_mul_iff_of_pos_right ht).mp
  rw [map_sub,add_mul,mul_right_comm (-t⁻¹),neg_mul,inv_mul_cancel₀ ht.ne']
  linarith

/-- The slopes over a compact subset of the open domain have a common operator-norm bound. -/
theorem bounded_subgradOn {Ω K : Set E} (ho : IsOpen Ω) (hk : IsCompact K) (hko : K ⊆ Ω)
    {φ : E → ℝ} (hc : ConvexOn ℝ Ω φ) :
    ∃ R : ℝ, ∀ x ∈ K, ∀ p ∈ subgradOn Ω φ x, ‖p‖ ≤ R := by
  obtain ⟨δ,hδ,hu⟩ := hk.exists_cthickening_subset_open ho hko
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk.cthickening
    ((hc.locallyLipschitzOn ho).mono hu)
  refine ⟨L,?_⟩
  intro x hx p hp
  have hb := closedBall_subset_cthickening hx δ
  have hx' := hb (mem_closedBall_self hδ.le)
  have bound (v : E) (hv : ‖v‖ < δ) : p v ≤ L * ‖v‖ := by
    have hdist : dist (x+v) x = ‖v‖ := by simp [dist_eq_norm]
    have hy := hb (show x+v ∈ closedBall x δ by rw [mem_closedBall,hdist]; exact hv.le)
    have hl := hL.dist_le_mul (x+v) hy x hx'
    rw [Real.dist_eq,hdist] at hl
    have hs := hp (x+v) (hu hy)
    simp only [add_sub_cancel_left] at hs
    linarith [le_abs_self (φ (x+v)-φ x)]
  apply ContinuousLinearMap.opNorm_le_of_ball hδ L.property
  intro v hv
  have hn : ‖v‖ < δ := by simpa [mem_ball] using hv
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨by simpa using neg_le_neg (bound (-v) (by simpa using hn)),bound v hn⟩

theorem compact_subgradOn_graph {Ω K : Set E} (ho : IsOpen Ω) (hk : IsCompact K) (hko : K ⊆ Ω)
    {φ : E → ℝ} (hc : ConvexOn ℝ Ω φ) :
    IsCompact {z : E × (E →L[ℝ] ℝ) | z.1 ∈ K ∧ z.2 ∈ subgradOn Ω φ z.1} := by
  obtain ⟨R,hR⟩ := bounded_subgradOn ho hk hko hc
  let B := K ×ˢ closedBall (0 : E →L[ℝ] ℝ) R
  have hb : IsCompact B := hk.prod (isCompact_closedBall _ _)
  let H (y : E) := {z ∈ B | φ z.1 + z.2 (y-z.1) ≤ φ y}
  have hH (y : E) : IsClosed (H y) := by
    apply hb.isClosed.isClosed_le _ continuousOn_const
    apply ((hc.continuousOn ho).comp continuousOn_fst (fun _ hz => hko hz.1)).add
    exact continuousOn_snd.clm_apply (continuousOn_const.sub continuousOn_fst)
  have he : {z : E × (E →L[ℝ] ℝ) | z.1 ∈ K ∧ z.2 ∈ subgradOn Ω φ z.1} = B ∩ ⋂ y ∈ Ω, H y := by
    ext z
    constructor
    · rintro ⟨hz,hp⟩
      have hB : z ∈ B := ⟨hz,mem_closedBall_zero_iff.mpr (hR z.1 hz z.2 hp)⟩
      exact ⟨hB,mem_iInter₂.mpr fun y hy => ⟨hB,hp y hy⟩⟩
    · exact fun hz => ⟨hz.1.1,fun y hy => (mem_iInter₂.mp hz.2 y hy).2⟩
  rw [he]
  exact hb.inter_right (isClosed_iInter fun y => isClosed_iInter fun _ => hH y)

/-- All the subgradients at a relative interior point of an affine piece
are subgradients everywhere on the closure of that piece inside the open domain. -/
theorem subgradOn_saturates_affine_piece {Ω K : Set E} (ho : IsOpen Ω) (hko : K ⊆ Ω)
    {φ : E → ℝ} (hc : ConvexOn ℝ Ω φ) (A : E →L[ℝ] ℝ) (b : ℝ) (aff : EqOn φ (fun z => A z+b) K)
    {x : E} (hx : x ∈ intrinsicInterior ℝ K) {p : E →L[ℝ] ℝ} (hp : p ∈ subgradOn Ω φ x) :
    ∀ y ∈ closure K ∩ Ω, φ y = φ x+p (y-x) ∧ p ∈ subgradOn Ω φ y := by
  have hxK := intrinsicInterior_subset hx
  obtain ⟨xx,hxx,hex⟩ := hx
  have eq : EqOn φ (fun y => φ x+p (y-x)) K := by
    intro y hy
    let R := affineSpan ℝ K
    let path (t : ℝ) : R := ⟨t • (x-y)+x,R.smul_vsub_vadd_mem t
      (subset_affineSpan ℝ K hxK) (subset_affineSpan ℝ K hy) (subset_affineSpan ℝ K hxK)⟩
    have hp₀ : path 0 = xx := Subtype.ext (by simp [path,hex])
    have cp : Continuous path := by
      apply Continuous.subtype_mk
      fun_prop
    have near : ∀ᶠ t : ℝ in 𝓝 0, (path t).val ∈ K := by
      exact (cp.tendsto 0) (hp₀.symm ▸ mem_interior_iff_mem_nhds.mp hxx)
    obtain ⟨t,ht,htK⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (near.filter_mono nhdsWithin_le_nhds)).exists
    have hplus := hp y (hko hy)
    have hminus := hp _ (hko htK)
    change φ y = φ x + p (y-x)
    simp only [aff hy,aff hxK,map_sub] at hplus ⊢
    rw [aff htK,aff hxK] at hminus
    change A x+b+p ((t • (x-y)+x)-x) ≤ A (t • (x-y)+x)+b at hminus
    simp only [add_sub_cancel_right,map_smul,map_sub,map_add,smul_eq_mul] at hminus
    by_contra h
    have strict := lt_of_le_of_ne hplus (Ne.symm h)
    have hlt : 0 < A y - A x - (p y - p x) := by linarith only [strict]
    nlinarith only [hminus,mul_pos ht hlt]
  have eq' := eq.of_subset_closure ((hc.continuousOn ho).mono inter_subset_right)
    (continuous_const.add (p.continuous.comp (continuous_id.sub continuous_const))).continuousOn
    (subset_inter subset_closure hko) inter_subset_left
  intro y hy
  refine ⟨eq' hy,?_⟩
  intro z hz
  have hh := hp z hz
  have ey : φ y = φ x+p (y-x) := eq' hy
  simp only [ey,map_sub]
  rw [map_sub] at hh
  linarith

end AFEquality
