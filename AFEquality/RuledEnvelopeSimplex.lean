/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledEnvelope

/-! The common contact simplex and its quantitative spread. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter
open scoped Classical Topology RealInnerProductSpace

/-- A positive barycentric representation is interior relative to the affine
span, even when the generating points span a proper affine subspace. -/
theorem positive_barycenter_mem_intrinsicInterior {k : ℕ} (v : Fin k → Space 3)
    (w : Fin k → ℝ) (pos : ∀ i, 0 < w i) (total : ∑ i, w i = 1) {x : Space 3}
    (bar : ∑ i, w i • v i = x) : x ∈ intrinsicInterior ℝ (convexHull ℝ (range v)) := by
  let K := convexHull ℝ (range v)
  have cv : Convex ℝ K := convex_convexHull ..
  have vert i : v i ∈ K := subset_convexHull ℝ _ (mem_range_self i)
  have mem : x ∈ K := bar ▸ cv.sum_mem (fun i _ => (pos i).le) total (fun i _ => vert i)
  let T := lineGerms K cv x mem
  have germs (i) : v i-x ∈ T := by
    let a (t : ℝ) (j : Fin k) := (1-t)*w j + if j=i then t else 0
    have near (j) : ∀ᶠ t : ℝ in 𝓝 0, 0 < a t j := by
      have cont : Continuous (fun t => a t j) := by by_cases e : j=i <;> simp [a,e] <;> fun_prop
      exact (cont.tendsto 0).eventually_const_lt (by simpa [a] using pos j)
    change ∀ᶠ t : ℝ in 𝓝 0, x+t • (v i-x) ∈ K
    filter_upwards [eventually_all.mpr near] with t ht
    have one : ∑ j, a t j = 1 := by simp [a,Finset.sum_add_distrib,← Finset.mul_sum,total]
    have h := cv.sum_mem (fun j _ => (ht j).le) one (fun j _ => vert j)
    have eq : ∑ j, a t j • v j = (1-t) • x+t • v i := by
      simp only [a,add_smul,mul_smul,ite_smul,zero_smul,Finset.sum_add_distrib,← Finset.smul_sum,
        bar,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [eq] at h
    convert h using 1
    module
  let A := affineSpan ℝ K
  let B := AffineSubspace.mk' x T
  have cover : A ≤ B := affineSpan_le.mpr (convexHull_min (by rintro _ ⟨i,rfl⟩; exact germs i) B.convex)
  have le : A.direction ≤ T := by simpa [B] using AffineSubspace.direction_le cover
  let a : A := ⟨x,subset_affineSpan ℝ K mem⟩
  let diff (z : A) : A.direction := ⟨z.val-x,AffineSubspace.vsub_mem_direction z.property a.property⟩
  have cont : Continuous diff := (continuous_subtype_val.sub continuous_const).subtype_mk _
  have atA : diff a = 0 := Subtype.ext (sub_self x)
  have limit : Tendsto diff (𝓝 a) (𝓝 0) := atA ▸ cont.tendsto a
  refine mem_intrinsicInterior.mpr ⟨a,mem_interior_iff_mem_nhds.mpr ?_,rfl⟩
  filter_upwards [limit (Separator.relative_patch_of_lineGerms cv mem A.direction le)] with z hz
  change x+(z.val-x) ∈ K at hz
  rwa [add_sub_cancel] at hz

/-- Every point of a convex set through its relative interior lies in
the full flat face of any contact set containing that convex set. -/
theorem simplex_subset_flatFace {Ω K : Set (Space 3)} {f : Space 3 → ℝ}
    (hf : ConvexOn ℝ Ω f) {x : Space 3} (rel : x ∈ intrinsicInterior ℝ K)
    {p : Space 3 →L[ℝ] ℝ} (inc : K ⊆ contactSet Ω f p) :
    K ⊆ flatFace (contactSet Ω f p) (convex_contactSet hf p) x (inc (intrinsicInterior_subset rel)) := by
  obtain ⟨a,inside,eq⟩ := mem_intrinsicInterior.mp rel
  intro y hy
  refine ⟨inc hy,?_⟩
  let A := affineSpan ℝ K
  have ax : x ∈ A := eq ▸ a.property
  let line (t : ℝ) : A := ⟨t • (y-x)+x,A.smul_vsub_vadd_mem t (subset_affineSpan ℝ K hy) ax ax⟩
  have continuousLine : Continuous line := (show Continuous (fun t : ℝ => t • (y-x)+x) by fun_prop).subtype_mk _
  have base : line 0 = a := Subtype.ext (by simp [line,eq])
  have hit := (continuousLine.tendsto 0) (base.symm ▸ mem_interior_iff_mem_nhds.mp inside)
  change ∀ᶠ t : ℝ in 𝓝 0, x+t • (y-x) ∈ contactSet Ω f p
  filter_upwards [hit] with t ht
  apply inc
  change t • (y-x)+x ∈ K at ht
  rwa [add_comm]

/-- The barycenter forces at least one nonacute pair of boundary vectors. -/
theorem spread_of_boundary_vertices {k : ℕ} (v : Fin k → Space 3) (w : Fin k → ℝ)
    {x c : Space 3} {r : ℝ} (inside : x ∈ ball c r) (bound : ∀ i, v i ∈ sphere c r)
    (pos : ∀ i, 0 < w i) (total : ∑ i, w i = 1) (bar : ∑ i, w i • v i = x) :
    ∃ i j, i ≠ j ∧ √2 * infDist x (sphere c r) ≤ dist (v i) (v j) := by
  cases k with
  | zero => simp at total
  | succ k =>
    let a : Fin (k+1) := 0
    let u i := v i-x
    have atA : u a ≠ 0 := fun h => (show dist x c < r from inside).ne
      ((sub_eq_zero.mp h) ▸ (show dist (v a) c=r from bound a))
    have eq : ∑ i, w i • u i = 0 := by simp [u,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,bar,total]
    obtain ⟨j,angle⟩ : ∃ j, ⟪u a,u j⟫ ≤ 0 := by
      by_contra! bad
      have strict : 0 < ∑ j, w j*⟪u a,u j⟫ := Finset.sum_pos (fun j _ => mul_pos (pos j) (bad j)) Finset.univ_nonempty
      have zero := congrArg (fun z => ⟪u a,z⟫) eq
      simp only [inner_sum,real_inner_smul_right,inner_zero_right] at zero
      linarith
    refine ⟨a,j,fun e => ?_,?_⟩
    · subst j
      exact (real_inner_self_pos.mpr atA).not_ge angle
    · let d := infDist x (sphere c r)
      have small (i) : d ≤ ‖u i‖ := by
        simpa [d,u,dist_eq_norm,dist_comm x (v i)] using
          (show infDist x (sphere c r) ≤ dist (v i) x from (infDist_le_dist_of_mem (bound i)).trans_eq (dist_comm ..))
      have h := norm_sub_sq_real (u a) (u j)
      have diff : u a-u j=v a-v j := by dsimp [u]; abel
      rw [diff] at h
      rw [dist_eq_norm]
      have leSq : (√2*d)^2 ≤ ‖v a-v j‖^2 := by
        rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
        nlinarith only [h,angle,pow_le_pow_left₀ (show 0 ≤ d from infDist_nonneg) (small a) 2,
          pow_le_pow_left₀ (show 0 ≤ d from infDist_nonneg) (small j) 2]
      exact (le_abs_self _).trans (abs_le_of_sq_le_sq leSq (norm_nonneg _))

/-- One simplex works for every supporting covector at the point. Its
vertices witness the diameter lower bound even for unbounded contact sets. -/
theorem ballEnvelope_contact_simplex {Ω : Set (Space 3)} (ho : IsOpen Ω)
    {f : Space 3 → ℝ} (hf : ConvexOn ℝ Ω f) {c x : Space 3} {r : ℝ}
    (hr : 0 < r) (inc : closedBall c r ⊆ Ω) (hx : x ∈ ball c r) :
    let g := ballEnvelope c r f
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ 4 ∧ ∃ v : Fin k → Space 3, AffineIndependent ℝ v ∧
      (∀ i, v i ∈ sphere c r) ∧ x ∈ intrinsicInterior ℝ (convexHull ℝ (range v)) ∧
      (∀ p ∈ subgradOn Ω g x, convexHull ℝ (range v) ⊆ contactSet Ω g p) ∧
      ∃ i j, i ≠ j ∧ √2 * infDist x (sphere c r) ≤ dist (v i) (v j) := by
  intro g
  obtain ⟨cv,_,_,env,_⟩ := ballEnvelope_properties ho hf hr inc
  have hΩ := inc (ball_subset_closedBall hx)
  have hull := convexHull_sphere_eq_closedBall c hr.le
  obtain ⟨p,hp⟩ := subgradOn_nonempty ho cv hΩ
  obtain ⟨k,hk,v,w,hv,ind,pos,total,bar⟩ := envelope_contact_simplex (isCompact_sphere c r)
    (hull.symm ▸ inc) ((cv.continuousOn ho).mono (sphere_subset_closedBall.trans inc)) env
    (show x ∈ convexHull ℝ (sphere c r) ∩ contactSet Ω g p from ⟨hull.symm ▸ ball_subset_closedBall hx,hΩ,hp⟩)
  obtain ⟨a,b,ne,spread⟩ := spread_of_boundary_vertices v w hx (fun i => (hv i).1) pos total bar
  have size : 2 ≤ k := by
    have := a.isLt
    have := b.isLt
    have := Fin.val_ne_of_ne ne
    omega
  have vertices : range v ⊆ closedBall c r := by
    rintro _ ⟨i,rfl⟩
    exact sphere_subset_closedBall (hv i).1
  have KΩ := (convexHull_min vertices (convex_closedBall c r)).trans inc
  have cp : convexHull ℝ (range v) ⊆ contactSet Ω g p := convexHull_min
    (by rintro _ ⟨i,rfl⟩; exact (hv i).2) (convex_contactSet cv p)
  have rel := positive_barycenter_mem_intrinsicInterior v w pos total bar
  refine ⟨k,size,hk,v,ind,fun i => (hv i).1,rel,?_,a,b,ne,spread⟩
  intro q hq z hz
  have aff : EqOn g (fun y => p y + (g x-p x)) (convexHull ℝ (range v)) := by
    intro y hy
    linarith [contact_intercept (cp hy) (show x ∈ contactSet Ω g p from ⟨hΩ,hp⟩)]
  exact ⟨KΩ hz,(subgradOn_saturates_affine_piece ho KΩ cv p _ aff rel hq _ ⟨subset_closure hz,KΩ hz⟩).2⟩

end AFEquality.Parabolic
