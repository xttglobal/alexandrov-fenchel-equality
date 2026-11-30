/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.EnvelopeBoxAssignment
import AFEquality.MinimalContactFace
import AFEquality.WallSlopes

/-! The envelope forces the directions of nearby flats to approach the ruling
at the base point. The bound is uniform over the normals to a flat,
including normals to one-dimensional flats. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology RealInnerProductSpace

private theorem barycentric_flat {ι : Type*} [Fintype ι] {Ω : Set (Space 3)}
    {f : Space 3 → ℝ} (cf : ConvexOn ℝ Ω f) {p : Space 3 →L[ℝ] ℝ}
    (v : ι → Space 3) (hv : ∀ j, v j ∈ contactSet Ω f p)
    (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) {x : Space 3}
    (bar : ∑ j, w j • v j = x) {j : ι} (pos : 0 < w j) :
    v j - x ∈ flatDirectionsOn Ω f x := by
  classical
  let C := contactSet Ω f p
  have cv := convex_contactSet cf p
  have hx : x ∈ C := bar ▸ cv.sum_mem (fun i _ => hw i) hs (fun i _ => hv i)
  rw [flatDirectionsOn_eq_lineGerms cf hx.1 hx.2,SetLike.mem_coe,mem_lineGerms_iff]
  have le1 := (Finset.single_le_sum (f := w) (fun i _ => hw i) (Finset.mem_univ j)).trans_eq hs
  refine ⟨w j,pos,?_,?_⟩
  · convert cv hx (hv j) (sub_nonneg.mpr le1) (hw j) (sub_add_cancel 1 (w j)) using 1
    module
  let b (i : ι) := (1+w j)*w i - if i=j then w j else 0
  have nn (i) : 0 ≤ b i := by
    by_cases h : i=j
    · subst i
      simp [b]
      nlinarith [sq_nonneg (w j)]
    · simpa [b,h] using mul_nonneg (show 0 ≤ 1+w j by linarith) (hw i)
  have sum : ∑ i, b i=1 := by simp [b,Finset.sum_sub_distrib,← Finset.mul_sum,hs]
  have inC := cv.sum_mem (fun i _ => nn i) sum (fun i _ => hv i)
  have eq : ∑ i, b i • v i = (1+w j) • x-w j • v j := by
    simp only [b,sub_smul,Finset.sum_sub_distrib,mul_smul,ite_smul,zero_smul,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,← Finset.smul_sum,bar]
  rw [eq] at inC
  convert inC using 1
  module

private theorem simplex_normals {S Ω : Set (Space 3)} (comp : IsCompact S) (op : IsOpen Ω)
    (inc : S ⊆ Ω) {f : Space 3 → ℝ} (cf : ConvexOn ℝ Ω f) {e : Space 3}
    (apart : (0 : Space 3) ∉ S) (flat : flatDirectionsOn Ω f 0 ⊆ (ℝ ∙ e : Submodule ℝ _))
    {θ : ℝ} (pos : 0 < θ) (k : ℕ) :
    ∀ᶠ x in 𝓝 (0 : Space 3), ∀ (p : Space 3 →L[ℝ] ℝ)
      (v : Fin (k+1) → Space 3) (w : Fin (k+1) → ℝ) (n : Space 3),
      (∀ j, v j ∈ S ∩ contactSet Ω f p) → w ∈ stdSimplex ℝ (Fin (k+1)) →
      (∑ j, w j • v j) = x → ‖n‖ = 1 → (∀ j, ⟪n,v j-x⟫=0) → |⟪n,e⟫| < θ := by
  classical
  by_contra fail
  obtain ⟨x,hx,bad⟩ := exists_seq_forall_of_frequently (not_eventually.mp fail)
  push_neg at bad
  choose p v w n hv hw bar unit orth large using bad
  let Γ := {z : Space 3 × (Space 3 →L[ℝ] ℝ) | z.1 ∈ S ∧ z.2 ∈ subgradOn Ω f z.1}
  let D := (stdSimplex ℝ (Fin (k+1)) ×ˢ (univ.pi (fun _ : Fin (k+1) => Γ))) ×ˢ
    sphere (0 : Space 3) 1
  have dc : IsCompact D := ((isCompact_stdSimplex _ _).prod
    (isCompact_univ_pi fun _ => compact_subgradOn_graph op comp inc cf)).prod (isCompact_sphere _ _)
  let data (t : ℕ) := ((w t,fun j => (v t j,p t)),n t)
  have hd (t) : data t ∈ D := ⟨⟨hw t,fun j _ => ⟨(hv t j).1,(hv t j).2.2⟩⟩,
    mem_sphere_zero_iff_norm.mpr (unit t)⟩
  obtain ⟨z,hz,σ,mono,lim⟩ := dc.tendsto_subseq hd
  let u (j : Fin (k+1)) := (z.1.2 j).1
  let q := (z.1.2 0).2
  have normals : Tendsto (fun t => n (σ t)) atTop (𝓝 z.2) := lim.snd_nhds
  have weights (j) : Tendsto (fun t => w (σ t) j) atTop (𝓝 (z.1.1 j)) :=
    tendsto_pi_nhds.mp lim.fst_nhds.fst_nhds j
  have pts (j) : Tendsto (fun t => (v (σ t) j,p (σ t))) atTop (𝓝 (z.1.2 j)) :=
    tendsto_pi_nhds.mp lim.fst_nhds.snd_nhds j
  have mem (j) : u j ∈ S ∩ contactSet Ω f q := by
    obtain ⟨s,slope⟩ := hz.1.2 j trivial
    have same : (z.1.2 j).2=q := tendsto_nhds_unique (pts j).snd_nhds (pts 0).snd_nhds
    exact ⟨s,inc s,same ▸ slope⟩
  have xlim := hx.comp mono.tendsto_atTop
  have bary : ∑ j, z.1.1 j • u j = 0 := tendsto_nhds_unique
    (tendsto_finsetSum Finset.univ (fun j _ => (weights j).smul (pts j).fst_nhds))
    (by simpa only [bar,Function.comp_def] using xlim)
  obtain ⟨j,hj⟩ : ∃ j, 0 < z.1.1 j := by
    by_contra! no
    have all (j) := le_antisymm (no j) (hz.1.1.1 j)
    have s := hz.1.1.2
    simp [all] at s
  have dir := barycentric_flat cf u (fun i => (mem i).2) z.1.1 hz.1.1.1 hz.1.1.2 bary hj
  rw [sub_zero] at dir
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (flat dir)
  have ane : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ha
    exact apart (ha.symm ▸ (mem j).1)
  have o : ⟪z.2,u j⟫=0 := by
    have limInner := normals.inner (𝕜 := ℝ) ((pts j).fst_nhds.sub xlim)
    simpa only [sub_zero] using tendsto_nhds_unique limInner
      (show Tendsto (fun t => ⟪n (σ t),v (σ t) j - x (σ t)⟫) atTop (𝓝 0) by
        simpa only [orth] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop)))
  rw [← ha,real_inner_smul_right] at o
  have vanish := (mul_eq_zero.mp o).resolve_left ane
  have bound : θ ≤ |⟪z.2,e⟫| := ge_of_tendsto'
    (normals.inner (𝕜 := ℝ) (tendsto_const_nhds (x := e))).abs (fun t => large (σ t))
  rw [vanish,abs_zero] at bound
  exact pos.not_ge bound

/-- Polar form of the direction bound. A unit normal to the local flat is
uniformly nearly perpendicular to the limiting ruling direction. -/
theorem nearby_flat_normals {S Ω : Set (Space 3)} (hs : IsCompact S) (op : IsOpen Ω)
    (inc : convexHull ℝ S ⊆ Ω) {f : Space 3 → ℝ} (cf : ConvexOn ℝ Ω f)
    (env : EqOn f (boundaryEnvelope S f) (convexHull ℝ S)) (apart : (0 : Space 3) ∉ S)
    {e : Space 3} (flat : flatDirectionsOn Ω f 0 ⊆ (ℝ ∙ e : Submodule ℝ _))
    {θ : ℝ} (pos : 0 < θ) :
    ∀ᶠ x in 𝓝 (0 : Space 3), x ∈ convexHull ℝ S → ∀ n : Space 3, ‖n‖ = 1 →
      (∀ d ∈ flatDirectionsOn Ω f x, ⟪n,d⟫=0) → |⟪n,e⟫| < θ := by
  have sub := (subset_convexHull ℝ S).trans inc
  have each (k : Fin 4) := simplex_normals hs op sub cf apart flat pos k.val
  filter_upwards [eventually_all.mpr each] with x step
  intro inHull n unit orth
  obtain ⟨p,hp⟩ := subgradOn_nonempty op cf (inc inHull)
  obtain ⟨k,dim,v,w,mem,_,hw,hsum,bar⟩ := envelope_contact_simplex hs inc
    ((cf.continuousOn op).mono sub) env (show x ∈ _ ∩ contactSet Ω f p from ⟨inHull,inc inHull,hp⟩)
  cases k with
  | zero => simp at hsum
  | succ k =>
    exact step ⟨k,by omega⟩ p v w n mem ⟨fun j => (hw j).le,hsum⟩ bar unit
      (fun j => orth _ (barycentric_flat cf v (fun i => (mem i).2) w (fun i => (hw i).le) hsum bar (hw j)))

end AFEquality.Parabolic
