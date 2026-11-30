/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ParabolicWidth
import AFEquality.Subgradients
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Order.IntermediateValue

/-! Convex contact sets, the ruling condition and one-sidedness. -/

noncomputable section
namespace AFEquality.Parabolic
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def contactSet (Ω : Set E) (φ : E → ℝ) (p : E →L[ℝ] ℝ) :=
  {x ∈ Ω | p ∈ subgradOn Ω φ x}

theorem contact_intercept {Ω : Set E} {φ : E → ℝ} {p : E →L[ℝ] ℝ} {a b : E}
    (ha : a ∈ contactSet Ω φ p) (hb : b ∈ contactSet Ω φ p) :
    φ a-p a = φ b-p b := by
  have ab := ha.2 b hb.1
  have ba := hb.2 a ha.1
  rw [map_sub] at ab ba
  linarith

theorem contact_affine {Ω : Set E} {φ : E → ℝ} (hf : ConvexOn ℝ Ω φ) {p : E →L[ℝ] ℝ}
    {a b : E} (ha : a ∈ contactSet Ω φ p) (hb : b ∈ contactSet Ω φ p)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t=1) :
    φ (s • a+t • b) = s*φ a + t*φ b := by
  have hΩ := hf.1 ha.1 hb.1 hs ht he
  apply (hf.2 ha.1 hb.1 hs ht he).antisymm
  have lower := ha.2 _ hΩ
  rw [map_sub,map_add,map_smul,map_smul] at lower
  simp only [smul_eq_mul] at lower
  change s * φ a + t * φ b ≤ φ (s • a+t • b)
  have e := contact_intercept ha hb
  nlinarith only [lower,congrArg (fun r : ℝ => r*(φ a-p a)) he,
    congrArg (fun r : ℝ => t*r) e]

theorem convex_contactSet {Ω : Set E} {φ : E → ℝ} (hf : ConvexOn ℝ Ω φ) (p : E →L[ℝ] ℝ) :
    Convex ℝ (contactSet Ω φ p) := by
  intro x hx y hy a b ha hb hsum
  refine ⟨hf.1 hx.1 hy.1 ha hb hsum,?_⟩
  intro z hz
  have lower := hx.2 z hz
  have intercept := contact_intercept hx hy
  rw [contact_affine hf hx hy ha hb hsum,map_sub,map_add,map_smul,map_smul]
  rw [map_sub] at lower
  simp only [smul_eq_mul]
  nlinarith only [lower,congrArg (fun r : ℝ => b*r) intercept,
    congrArg (fun r : ℝ => r*(φ x-p x)) hsum]

/-- In a convex combination of contacts with a common slope, every vertex of
positive weight determines a symmetric flat direction at the barycenter. The
other weights may vanish, as they can in the limiting simplex of the
envelope crossing theorem. -/
theorem positive_contact_vertex_flat {ι : Type*} [Fintype ι] {Ω : Set E} {φ : E → ℝ}
    (hf : ConvexOn ℝ Ω φ) {p : E →L[ℝ] ℝ} (v : ι → E) (hv : ∀ i, v i ∈ contactSet Ω φ p)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) {x : E}
    (bar : ∑ i, w i • v i = x) {i : ι} (hi : 0 < w i) :
    v i-x ∈ symmetricFlatDirections φ x := by
  classical
  let C := contactSet Ω φ p
  have hc : Convex ℝ C := convex_contactSet hf p
  have hx : x ∈ C := bar ▸ hc.sum_mem (fun j _ => hw j) hw₁ (fun j _ => hv j)
  have hle : w i ≤ 1 := (Finset.single_le_sum (f := w) (fun j _ => hw j) (Finset.mem_univ i)).trans_eq hw₁
  have hplus : x + w i • (v i-x) ∈ C := by
    convert hc hx (hv i) (sub_nonneg.mpr hle) (hw i) (sub_add_cancel 1 (w i)) using 1
    module
  let b (j : ι) := (1+w i)*w j - if j=i then w i else 0
  have hb (j : ι) : 0 ≤ b j := by
    by_cases e : j=i
    · subst j
      simp only [b,ite_true,eq_self]
      nlinarith [sq_nonneg (w i)]
    · simpa only [b,if_neg e,sub_zero] using mul_nonneg (by linarith [hw i] : 0 ≤ 1+w i) (hw j)
  have b₁ : ∑ j, b j = 1 := by
    simp [b,Finset.sum_sub_distrib,← Finset.mul_sum,hw₁]
  have hminus : x - w i • (v i-x) ∈ C := by
    have h := hc.sum_mem (fun j _ => hb j) b₁ (fun j _ => hv j)
    have e : ∑ j, b j • v j = (1+w i) • x - w i • v i := by
      simp only [b,sub_smul,Finset.sum_sub_distrib,mul_smul,ite_smul,zero_smul,
        Finset.sum_ite_eq',Finset.mem_univ,if_true,← Finset.smul_sum,bar]
    rw [e] at h
    convert h using 1
    module
  have left := contact_intercept (show _ ∈ contactSet Ω φ p from hplus) hx
  have right := contact_intercept (show _ ∈ contactSet Ω φ p from hminus) hx
  simp only [map_add,map_sub,map_smul,smul_eq_mul] at left right
  exact ⟨w i,hi,by linarith⟩

/-- At an interior point of a flat simplex every vertex has the same supporting slope
as the point. This yields the boundary-vertex conclusion for envelope contacts from the
common contact simplex of the envelopes. -/
theorem contact_vertices_of_affine_combination {ι : Type*} [Fintype ι]
    {Ω : Set E} {φ : E → ℝ} {p : E →L[ℝ] ℝ} {x : E}
    (hx : x ∈ contactSet Ω φ p) (v : ι → E) (hv : ∀ i, v i ∈ Ω)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hw₁ : ∑ i, w i = 1)
    (hp : ∑ i, w i • v i = x) (hφ : ∑ i, w i*φ (v i) = φ x) :
    ∀ i, v i ∈ contactSet Ω φ p := by
  let gap (i) := φ (v i) - (φ x + p (v i-x))
  have pos (i) : 0 ≤ gap i := sub_nonneg.mpr (hx.2 _ (hv i))
  have zero : ∑ i, w i * gap i = 0 := by
    have hh := congrArg p hp
    simp only [map_sum,map_smul,smul_eq_mul] at hh
    simp only [gap,map_sub,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.sum_mul,hw₁,hφ,hh,one_mul]
    ring
  intro i
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hw j).le (pos j))).mp
    zero i (Finset.mem_univ i)
  have e := (mul_eq_zero.mp h).resolve_left (hw i).ne'
  refine ⟨hv i,?_⟩
  intro y hy
  have hxy := hx.2 y hy
  simp only [gap,map_sub] at e hxy ⊢
  linarith

/-- A line belongs to one of the two ruling families of the graph z=xy. -/
def sameRuling (a b : Space 3) : Prop :=
  (a 0=b 0 ∧ b 2-a 2=a 0*(b 1-a 1)) ∨ (a 1=b 1 ∧ b 2-a 2=a 1*(b 0-a 0))

theorem height_eq_of_sameRuling {a b : Space 3} (h : sameRuling a b) : height a = height b := by
  rcases h with ⟨he,hs⟩ | ⟨he,hs⟩ <;> simp only [height] <;> rw [← he] <;> nlinarith

/-- Contact sets lie on one side of the quadric, by the ruling
restriction on flat segments through graph points. Only the restriction
at a point of an open segment is needed. -/
theorem contact_one_side {Ω N : Set (Space 3)} {φ : Space 3 → ℝ} (hf : ConvexOn ℝ Ω φ)
    (flats : ∀ a ∈ N, ∀ b ∈ N, ∀ s ∈ Ioo (0:ℝ) 1, height (chord s a b) = 0 →
      (∀ t ∈ Icc (0:ℝ) 1, φ (chord t a b) = (1-t)*φ a+t*φ b) → sameRuling a b)
    (p : Space 3 →L[ℝ] ℝ) : (∀ x ∈ contactSet Ω φ p ∩ N, 0 ≤ height x) ∨
      (∀ x ∈ contactSet Ω φ p ∩ N, height x ≤ 0) := by
  by_contra! H
  obtain ⟨⟨a,ha,ha'⟩,b,hb,hb'⟩ := H
  let f (t : ℝ) := height (chord t a b)
  have hcont : Continuous f := by unfold f height chord; fun_prop
  have ha0 : f 0 < 0 := by simpa [f,chord] using ha'
  have hb1 : 0 < f 1 := by simpa [f,chord] using hb'
  obtain ⟨s,hs,he⟩ := intermediate_value_Ioo (a := (0:ℝ)) (b := 1) zero_le_one
    hcont.continuousOn (show (0:ℝ) ∈ Ioo (f 0) (f 1) from ⟨ha0,hb1⟩)
  have hr := flats a ha.2 b hb.2 s hs he (fun t ht =>
    contact_affine hf ha.1 hb.1 (sub_nonneg.mpr ht.2) ht.1 (by ring))
  linarith [height_eq_of_sameRuling hr]

end AFEquality.Parabolic
