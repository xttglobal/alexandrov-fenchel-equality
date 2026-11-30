/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BlockProjectionBounds
import AFEquality.BlockProjectionFactors
import AFEquality.SphericalCentering

/-! Continuity of normalized composite projections for Hausdorff-convergent exterior tuples. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory Filter Metric
open scoped Topology Pointwise
variable {n q m d : ℕ}

theorem continuous_linearImage_body (T : Space n →ₗ[ℝ] Space d) : Continuous (linearImage T) := by
  let A := LinearMap.toContinuousLinearMap T
  have near (K L : Body n) {x : Space d} (hx : x ∈ linearImage T K) :
      ∃ y ∈ (linearImage T L : Set (Space d)), dist x y ≤ ‖A‖*dist K L := by
    obtain ⟨z,hz,rfl⟩ := hx
    obtain ⟨w,hw,e⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty z
    have close : dist z w ≤ dist K L := e ▸ infDist_le_hausdorffDist_of_mem hz ConvexBody.hausdorffEDist_ne_top
    exact ⟨T w,⟨w,hw,rfl⟩,(A.lipschitz.dist_le_mul z w).trans (mul_le_mul_of_nonneg_left close (norm_nonneg A))⟩
  have lip : LipschitzWith ‖A‖₊ (linearImage T) := by
    apply LipschitzWith.of_dist_le_mul
    intro K L
    apply hausdorffDist_le_of_mem_dist (mul_nonneg (norm_nonneg _) dist_nonneg) (fun _ h => near K L h)
    intro y hy
    obtain ⟨x,hx,hd⟩ := near L K hy
    exact ⟨x,hx,hd.trans_eq (by rw [dist_comm L K])⟩
  exact lip.continuous

theorem continuous_blockNormalization (S : Submodule ℝ (Space (q+d+1))) (c : Module.finrank ℝ Sᗮ = q) :
    Continuous (blockNormalization (d:=d) S c) := by
  apply continuous_const.mul
  apply (continuous_mixedVolume q).comp
  exact continuous_pi fun i => (continuous_linearImage_body (orthogonalCoordinates Sᗮ c)).comp (continuous_apply i)

theorem sphere_integral_joint_limit {fj : ℕ → C(Sphere n,ℝ)} {f : C(Sphere n,ℝ)}
    {μj : ℕ → FiniteMeasure (Sphere n)} {μ : FiniteMeasure (Sphere n)}
    (hf : Tendsto fj atTop (𝓝 f)) (hm : Tendsto μj atTop (𝓝 μ)) :
    Tendsto (fun j => ∫ u, fj j u ∂(μj j)) atTop (𝓝 (∫ u, f u ∂μ)) := by
  have fixed (g : C(Sphere n,ℝ)) := ((FiniteMeasure.continuous_integral_continuousMap g).tendsto μ).comp hm
  have mass : Tendsto (fun j => (μj j : Measure (Sphere n)).real univ) atTop (𝓝 ((μ : Measure (Sphere n)).real univ)) := by
    simpa only [ContinuousMap.one_apply,Function.comp_def,integral_const,smul_eq_mul,mul_one] using fixed 1
  have normlim : Tendsto (fun j => ‖fj j-f‖) atTop (𝓝 0) := by
    simpa using (hf.sub (tendsto_const_nhds (x:=f))).norm
  have err : Tendsto (fun j => ∫ u, (fj j u-f u) ∂(μj j)) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun _ => dist_nonneg) (g:=fun j => ‖fj j-f‖ * (μj j : Measure (Sphere n)).real univ)
    · intro j
      rw [dist_zero_right]
      apply norm_integral_le_of_norm_le_const
      exact Eventually.of_forall fun u => (fj j - f).norm_coe_le_norm u
    · simpa using normlim.mul mass
  have hi (j) (g : C(Sphere n,ℝ)) : Integrable g (μj j : Measure (Sphere n)) :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simpa only [Function.comp_def,Pi.add_apply,integral_sub (hi _ _) (hi _ _),sub_add_cancel,zero_add] using err.add (fixed f)

theorem blockTrace_tendsto (S : Submodule ℝ (Space (q+d+1))) (s : Module.finrank ℝ S = d+1)
    {Bs : ℕ → Fin q → Body (q+d+1)} {B : Fin q → Body (q+d+1)} (hb : Tendsto Bs atTop (𝓝 B))
    {g : ℕ → ℝ} {γ : ℝ} (hg : 0 < γ) (gc : Tendsto g atTop (𝓝 γ))
    {fj : ℕ → differenceSpace (q+d+1)} {f : differenceSpace (q+d+1)} (hf : Tendsto (fun j => (fj j).val) atTop (𝓝 f.val))
    (A : Fin d → Body (d+1)) :
    Tendsto (fun j => blockTrace S s (Bs j) (g j) (fj j) A) atTop (𝓝 (blockTrace S s B γ f A)) := by
  simp only [blockTrace_apply]
  apply Tendsto.mul _ (sphere_integral_joint_limit hf (block_area_tendsto S s hb A))
  exact tendsto_const_nhds.div (tendsto_const_nhds.mul gc) (mul_ne_zero (by positivity) hg.ne')

private theorem compact_centered_limits (U W : ℕ → Body n) (R : ℝ)
    (uR : ∀ j, (U j : Set (Space n)) ⊆ closedBall 0 R)
    (wR : ∀ j, (W j : Set (Space n)) ⊆ closedBall 0 R)
    (p : C(Sphere n,ℝ)) (ident : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop → ∀ Y Z : Body n,
      Tendsto (fun j => (asDifference (U (k j)) (W (k j))).val) atTop (𝓝 (asDifference Y Z).val) →
      sphereCenter n (asDifference Y Z).val = p) :
    Tendsto (fun j => sphereCenter n (asDifference (U j) (W j)).val) atTop (𝓝 p) := by
  let H := {K : Body n | (K : Set (Space n)) ⊆ closedBall 0 R}
  have hc : IsCompact H := isCompact_bodies_subset (isCompact_closedBall 0 R)
  apply tendsto_of_subseq_tendsto
  intro ns nsTop
  obtain ⟨⟨Y,Z⟩,_,ms,mono,cv⟩ := (hc.prod hc).tendsto_subseq (x:=fun i => (U (ns i),W (ns i)))
    (fun i => ⟨uR _,wR _⟩)
  let k := ns ∘ ms
  have cvU : Tendsto (fun j => U (k j)) atTop (𝓝 Y) := cv.fst_nhds
  have cvW : Tendsto (fun j => W (k j)) atTop (𝓝 Z) := cv.snd_nhds
  have conv : Tendsto (fun j => (asDifference (U (k j)) (W (k j))).val) atTop (𝓝 (asDifference Y Z).val) :=
    (((lipschitz_sphereSupport n).continuous.tendsto Y).comp cvU).sub
      (((lipschitz_sphereSupport n).continuous.tendsto Z).comp cvW)
  refine ⟨ms,?_⟩
  rw [← ident k (nsTop.comp mono.tendsto_atTop) Y Z conv]
  exact ((sphereCenter n).continuous.tendsto _).comp conv

private theorem shapeTests_tendsto (A : Fin d → Body (d+1))
    {Fj : ℕ → differenceSpace (d+1)} {F : differenceSpace (d+1)}
    (cv : Tendsto (fun j => (Fj j).val) atTop (𝓝 F.val)) :
    Tendsto (fun j => shapeTests d (Fj j) A) atTop (𝓝 (shapeTests d F A)) :=
  ((continuous_sphere_integral (mixedAreaMeasure A : Measure (Sphere (d+1)))).tendsto F.val).comp cv

theorem compact_projection_limit (S : Submodule ℝ (Space (q+(m+1)+1)))
    (s : Module.finrank ℝ S = m+2) (c : Module.finrank ℝ Sᗮ = q)
    {Bs : ℕ → Fin q → Body (q+(m+1)+1)} {B : Fin q → Body (q+(m+1)+1)} (hb : Tendsto Bs atTop (𝓝 B))
    {g : ℕ → ℝ} {γ : ℝ} (gs : ∀ j, 0 < g j) (hg : 0 < γ) (gc : Tendsto g atTop (𝓝 γ))
    {fj : ℕ → differenceSpace (q+(m+1)+1)} {f : differenceSpace (q+(m+1)+1)}
    (hf : Tendsto (fun j => (fj j).val) atTop (𝓝 f.val))
    (U W : ℕ → Body (m+2)) (R : ℝ) (uR : ∀ j, (U j : Set (Space (m+2))) ⊆ closedBall 0 R)
    (wR : ∀ j, (W j : Set (Space (m+2))) ⊆ closedBall 0 R)
    (reps : ∀ j, blockProjection S s c (Bs j) (gs j) (fj j) =
      (LinearMap.ker (shapeTests (m+1))).mkQ (asDifference (U j) (W j)))
    (p : differenceSpace (m+2)) (hp : blockProjection S s c B hg f = (LinearMap.ker (shapeTests (m+1))).mkQ p) :
    Tendsto (fun j => sphereCenter (m+2) (asDifference (U j) (W j)).val) atTop (𝓝 (sphereCenter (m+2) p.val)) := by
  apply compact_centered_limits U W R uR wR
  intro k kt Y Z conv
  apply sphereCenter_eq_of_class_eq
  apply Eq.trans _ hp
  symm
  apply (blockProjection_eq_iff S s c B hg f (asDifference Y Z)).mpr
  intro A
  have e (j : ℕ) := (blockProjection_eq_iff S s c (Bs (k j)) (gs (k j)) (fj (k j))
    (asDifference (U (k j)) (W (k j)))).mp (reps (k j)) A
  have lhs : Tendsto (fun j => blockTrace S s (Bs (k j)) (g (k j)) (fj (k j)) A) atTop
      (𝓝 (blockTrace S s B γ f A)) := (blockTrace_tendsto S s hb hg gc hf A).comp kt
  have rhs := shapeTests_tendsto A (Fj:=fun j => asDifference (U (k j)) (W (k j))) (F:=asDifference Y Z) conv
  exact tendsto_nhds_unique (lhs.congr e) rhs

end AFEquality.SubspaceProduct
