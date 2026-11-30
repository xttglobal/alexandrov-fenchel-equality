/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledQuadricProjective
import AFEquality.SummedFlats

/-! Projective transport of intrinsic flats and of the tuple's extreme-point condition. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Filter Module
open scoped Topology

theorem chart_mem_inverse (M : Transformation) {x : Space 3} (hx : x ∈ domain M) :
    chart M x ∈ domain M.symm := by
  change 0 < weight M.symm _
  rw [weight_inverse M (ne_of_gt hx)]
  exact inv_pos.mpr hx

theorem image_chart (M : Transformation) {V : Set (Space 3)} (pos : V ⊆ domain M) :
    chart M '' V = domain M.symm ∩ chart M.symm ⁻¹' V := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨chart_mem_inverse M (pos hy),by simpa [chart_inverse M (ne_of_gt (pos hy))] using hy⟩
  · rintro ⟨hx,hy⟩
    exact ⟨chart M.symm x,hy,chart_inverse M.symm (ne_of_gt hx)⟩

theorem open_image_chart (M : Transformation) {V : Set (Space 3)} (pos : V ⊆ domain M)
    (v : IsOpen V) : IsOpen (chart M '' V) := by
  rw [image_chart M pos]
  exact (continuousOn_chart M.symm).isOpen_inter_preimage (open_domain M.symm) v

theorem convex_image_chart (M : Transformation) {V : Set (Space 3)} (pos : V ⊆ domain M)
    (v : Convex ℝ V) : Convex ℝ (chart M '' V) := by
  rw [image_chart M pos]
  intro x hx y hy a b ha hb sum
  have hp := (convex_domain M.symm) hx.1 hy.1 ha hb sum
  refine ⟨hp,?_⟩
  change chart M.symm _ ∈ V
  rw [chart_combination M.symm hx.1 hy.1 sum]
  exact v hx.2 hy.2 (div_nonneg (mul_nonneg ha (le_of_lt hx.1)) (le_of_lt hp))
    (div_nonneg (mul_nonneg hb (le_of_lt hy.1)) (le_of_lt hp))
    (by rw [← add_div,← weight_combination M.symm x y sum,div_self (ne_of_gt hp)])

def tangent (M : Transformation) (x : Space 3) : Space 3 →ₗ[ℝ] Space 3 where
  toFun d := (M (d,0)).1 - (M (d,0)).2 • chart M x
  map_add' d e := by
    rw [show (d+e,(0:ℝ)) = (d,0)+(e,0) by simp,map_add]
    simp only [Prod.fst_add,Prod.snd_add,add_smul]
    abel
  map_smul' c d := by
    rw [show (c • d,(0:ℝ)) = c • (d,0) by simp,map_smul]
    simp [smul_sub,smul_smul]

private theorem tangent_lift (M : Transformation) (x d : Space 3) :
    (tangent M x d,0) = M (d,0) - (M (d,0)).2 • (chart M x,1) := by
  refine Prod.ext rfl ?_
  simp

theorem tangent_inverse (M : Transformation) {x : Space 3} (hx : x ∈ domain M) (d : Space 3) :
    tangent M.symm (chart M x) (tangent M x d) = d := by
  change (M.symm (tangent M x d,0)).1 -
    (M.symm (tangent M x d,0)).2 • chart M.symm (chart M x) = d
  rw [tangent_lift,map_sub,map_smul,M.symm_apply_apply,inverse_homogeneous M (ne_of_gt hx),
    chart_inverse M (ne_of_gt hx),smul_smul]
  simp

def tangentEquiv (M : Transformation) {x : Space 3} (hx : x ∈ domain M) : Space 3 ≃ₗ[ℝ] Space 3 :=
  LinearEquiv.ofLinear (tangent M x) (tangent M.symm (chart M x))
    (LinearMap.ext fun d => by
      simpa [chart_inverse M (ne_of_gt hx)] using tangent_inverse M.symm (chart_mem_inverse M hx) d)
    (LinearMap.ext (tangent_inverse M hx))

private theorem line_lift (M : Transformation) (x d : Space 3) (t : ℝ) :
    M (x+t • d,1) = M (x,1)+t • M (d,0) := by
  rw [← map_smul,← map_add]
  simp

theorem weight_line (M : Transformation) (x d : Space 3) (t : ℝ) :
    weight M (x+t • d) = weight M x+t*(M (d,0)).2 := congrArg Prod.snd (line_lift M x d t)

theorem chart_line (M : Transformation) {x : Space 3} (hx : x ∈ domain M) (d : Space 3) {t : ℝ}
    (ht : x+t • d ∈ domain M) :
    chart M (x+t • d) = chart M x + (t/weight M (x+t • d)) • tangent M x d := by
  have nz : weight M (x+t • d) ≠ 0 := ne_of_gt ht
  apply (smul_right_injective (Space 3) nz)
  change weight M (x+t • d) • chart M (x+t • d) = weight M (x+t • d) • _
  rw [weighted_chart M ht,smul_add,smul_smul,mul_div_cancel₀ _ nz,
    weight_line,add_smul,weighted_chart M hx,line_lift]
  change (M (x,1)).1 + t • (M (d,0)).1 = (M (x,1)).1 +
    (t*(M (d,0)).2) • chart M x + t • ((M (d,0)).1 - (M (d,0)).2 • chart M x)
  rw [smul_sub,smul_smul]
  abel

private def hasSlope (f : Space 3 → ℝ) (x d : Space 3) : Prop :=
  ∃ c : ℝ, ∀ᶠ t : ℝ in 𝓝 0, f (x+t • d) = f x+t*c

private theorem flat_iff_slope {Ω : Set (Space 3)} (ho : IsOpen Ω) {f : Space 3 → ℝ}
    (hf : ConvexOn ℝ Ω f) {x : Space 3} (hx : x ∈ Ω) (d : Space 3) :
    d ∈ flatDirectionsOn Ω f x ↔ hasSlope f x d := by
  constructor
  · obtain ⟨p,hp⟩ := subgradOn_nonempty ho hf hx
    rw [flatDirectionsOn_eq_lineGerms hf hx hp]
    intro h
    refine ⟨p d,?_⟩
    change ∀ᶠ t : ℝ in 𝓝 0, x+t • d ∈ Parabolic.contactSet Ω f p at h
    filter_upwards [h] with t ht
    have e := Parabolic.contact_intercept ht (show x ∈ Parabolic.contactSet Ω f p from ⟨hx,hp⟩)
    simp only [map_add,map_smul,smul_eq_mul] at e
    linarith
  · rintro ⟨c,hc⟩
    apply (mem_flatDirectionsOn_iff_eventually ho hf hx d).mpr
    have o : ∀ᶠ t : ℝ in 𝓝 0, x+t • d ∈ Ω := by
      have c : Continuous (fun t : ℝ => x+t • d) := by fun_prop
      exact (c.tendsto 0) (by simpa using ho.mem_nhds hx)
    have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
    filter_upwards [o,neg o,hc,neg hc] with t h₁ h₂ e₁ e₂
    change x+(-t) • d ∈ Ω at h₂
    change f (x+(-t) • d)=f x+(-t)*c at e₂
    simp only [neg_smul,← sub_eq_add_neg,neg_mul] at e₂ h₂
    exact ⟨h₁,h₂,by linarith⟩

private theorem slope_perspective (M : Transformation) {x d : Space 3} (hx : x ∈ domain M)
    {f : Space 3 → ℝ} (flat : hasSlope f (chart M x) (tangent M x d)) :
    hasSlope (perspective M f) x d := by
  obtain ⟨c,h⟩ := flat
  have line : Continuous (fun t : ℝ => x+t • d) := by fun_prop
  have pos : ∀ᶠ t : ℝ in 𝓝 0, x+t • d ∈ domain M :=
    (line.tendsto 0) (by simpa using (open_domain M).mem_nhds hx)
  have dil : Tendsto (fun t : ℝ => t / weight M (x+t • d)) (𝓝 0) (𝓝 0) := by
    have nz : weight M (x+(0:ℝ) • d) ≠ 0 := by simpa using (ne_of_gt hx)
    have ct : ContinuousAt (fun t : ℝ => t / weight M (x+t • d)) 0 :=
      continuousAt_id.div ((continuous_weight M).comp line).continuousAt nz
    simpa using ct.tendsto
  refine ⟨(M (d,0)).2 * f (chart M x)+c,?_⟩
  filter_upwards [dil h,pos] with t eq ht
  change f (chart M x + _ • _) = _ at eq
  rw [perspective,chart_line M hx d ht,eq,perspective,mul_add]
  change 0 < weight M (x+t • d) at ht
  dsimp only at *
  rw [← mul_assoc,mul_div_cancel₀ _ ht.ne']
  rw [weight_line]
  ring

theorem flat_perspective_iff (M : Transformation) {V Ω : Set (Space 3)} (hv : IsOpen V)
    (ho : IsOpen Ω) (cv : Convex ℝ V) (pos : V ⊆ domain M) (into : MapsTo (chart M) V Ω)
    {x : Space 3} (hx : x ∈ V) {f : Space 3 → ℝ} (hf : ConvexOn ℝ Ω f) (d : Space 3) :
    d ∈ flatDirectionsOn V (perspective M f) x ↔ tangent M x d ∈ flatDirectionsOn Ω f (chart M x) := by
  rw [flat_iff_slope hv (convexOn_perspective M cv pos into hf) hx,
    flat_iff_slope ho hf (into hx)]
  refine ⟨?_,slope_perspective M (pos hx)⟩
  intro h
  have p := pos hx
  have inv := chart_mem_inverse M p
  have q : hasSlope (perspective M f) (chart M.symm (chart M x))
      (tangent M.symm (chart M x) (tangent M x d)) := by
    rwa [chart_inverse M (ne_of_gt p),tangent_inverse M p]
  obtain ⟨c,hc⟩ := slope_perspective M.symm inv q
  refine ⟨c,?_⟩
  have line : Continuous (fun t : ℝ => chart M x+t • tangent M x d) := by fun_prop
  have near : ∀ᶠ t : ℝ in 𝓝 0, chart M x+t • tangent M x d ∈ domain M.symm :=
    (line.tendsto 0) (by simpa using (open_domain M.symm).mem_nhds inv)
  filter_upwards [near,hc] with t ht eq
  simpa only [show perspective M.symm (perspective M f) _ = _ from perspective_inverse M.symm f ht,
    show perspective M.symm (perspective M f) _ = _ from perspective_inverse M.symm f inv] using eq

/-- The intrinsic extremality condition used for a local convexity domain. -/
def extremeOn {n : ℕ} (Ω : Set (Space 3)) (F : Fin n → Space 3 → ℝ) (x : Space 3) : Prop :=
  ∀ I : Finset (Fin n), I.Nonempty →
    finrank ℝ (Submodule.span ℝ (flatDirectionsOn Ω (∑ j ∈ I, F j) x)) + I.card ≤ 3

/-- Each subcollection has the same flat dimension in the two charts.
Consequently the full extreme-point test is invariant under a projective change. -/
theorem extreme_perspective_iff {n : ℕ} (M : Transformation) {V Ω : Set (Space 3)} (hv : IsOpen V)
    (ho : IsOpen Ω) (cv : Convex ℝ V) (co : Convex ℝ Ω) (pos : V ⊆ domain M) (into : MapsTo (chart M) V Ω)
    {x : Space 3} (hx : x ∈ V) (F : Fin n → Space 3 → ℝ) (hf : ∀ j, ConvexOn ℝ Ω (F j)) :
    extremeOn V (fun j => perspective M (F j)) x ↔ extremeOn Ω F (chart M x) := by
  let G (j : Fin n) := perspective M (F j)
  let T := tangentEquiv M (pos hx)
  have hg j := convexOn_perspective M cv pos into (hf j)
  have same (I : Finset (Fin n)) :
      finrank ℝ (Submodule.span ℝ (flatDirectionsOn V (∑ j ∈ I,G j) x)) =
      finrank ℝ (Submodule.span ℝ (flatDirectionsOn Ω (∑ j ∈ I,F j) (chart M x))) := by
    let A := flatDirectionsOn V (∑ j ∈ I,G j) x
    let B := flatDirectionsOn Ω (∑ j ∈ I,F j) (chart M x)
    have iff (d : Space 3) : d ∈ A ↔ T d ∈ B := by
      change d ∈ flatDirectionsOn V (∑ j ∈ I,G j) x ↔ T d ∈ flatDirectionsOn Ω (∑ j ∈ I,F j) (chart M x)
      rw [flatDirectionsOn_sum hv cv hx G hg,flatDirectionsOn_sum ho co (into hx) F hf]
      exact ⟨fun h j hj => (flat_perspective_iff M hv ho cv pos into hx (hf j) d).mp (h j hj),
        fun h j hj => (flat_perspective_iff M hv ho cv pos into hx (hf j) d).mpr (h j hj)⟩
    have image : T '' A = B := by
      ext d
      exact ⟨fun ⟨e,he,eq⟩ => eq ▸ (iff e).mp he,
        fun h => ⟨T.symm d,(iff _).mpr (by simpa using h),T.apply_symm_apply d⟩⟩
    change finrank ℝ (Submodule.span ℝ A) = finrank ℝ (Submodule.span ℝ B)
    rw [← image]
    change _ = finrank ℝ (Submodule.span ℝ (T.toLinearMap '' A))
    rw [← Submodule.map_span]
    exact (Submodule.equivMapOfInjective _ T.injective _).finrank_eq
  exact ⟨fun h I hi => (same I) ▸ h I hi,fun h I hi => (same I).symm ▸ h I hi⟩

end AFEquality.RuledQuadric

