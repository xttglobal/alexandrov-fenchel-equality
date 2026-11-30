/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawCrossings
import AFEquality.RulingGapExclusion
import AFEquality.RuledEnvelopeSimplex

/-! Propagation of a supporting plane across a two-sided gap and onto
both partner edges. All supporting planes refer to the original functions. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module RuledQuadric
open scoped Topology

theorem gap_affine_germ {Ω : Set (Space 3)} {f : Space 3 → ℝ}
    (ho : IsOpen Ω) (hf : ConvexOn ℝ Ω f) (x d : Space 3) (s : ℝ)
    (inside : x+s • d ∈ Ω) (flat : d ∈ gapFlatSpace Ω f (x+s • d)) :
    ∃ A B : ℝ, (fun t : ℝ => f (x+t • d)) =ᶠ[𝓝 s] (fun t => A*t+B) := by
  obtain ⟨p,hp⟩ := subgradOn_nonempty ho hf inside
  let z := x+s • d
  have h : d ∈ flatDirectionsOn Ω f z := (gapFlatSpace_coe ho hf inside) ▸ flat
  rw [flatDirectionsOn_eq_lineGerms hf inside hp] at h
  change ∀ᶠ t : ℝ in 𝓝 0, z+t • d ∈ contactSet Ω f p at h
  have lim : Tendsto (fun t : ℝ => t-s) (𝓝 s) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => t-s) by fun_prop).tendsto s
  refine ⟨p d,f z-s*p d,?_⟩
  filter_upwards [lim h] with t ht
  have eq : z+(t-s) • d=x+t • d := by dsimp [z]; module
  change z+(t-s) • d ∈ contactSet Ω f p at ht
  rw [eq] at ht
  have val := contact_intercept ht (show z ∈ contactSet Ω f p from ⟨inside,hp⟩)
  simp only [z,map_add,map_smul,smul_eq_mul] at val ⊢
  linarith

/-- Every slope supporting a midpoint supports both ends of an affine chord. -/
theorem gap_contact_symmetric {Ω : Set (Space 3)} {f : Space 3 → ℝ} {p : Space 3 →L[ℝ] ℝ}
    {x d : Space 3} (hx : x ∈ contactSet Ω f p) (plus : x+d ∈ Ω) (minus : x-d ∈ Ω)
    (eq : f (x+d)+f (x-d)=2*f x) :
    x+d ∈ contactSet Ω f p ∧ x-d ∈ contactSet Ω f p := by
  have lo := hx.2 _ plus
  have hi := hx.2 _ minus
  simp only [add_sub_cancel_left,sub_sub_cancel_left,map_neg] at lo hi
  constructor
  · refine ⟨plus,fun y hy => ?_⟩
    have lower := hx.2 y hy
    rw [map_sub] at lower ⊢
    rw [map_add]
    linarith
  · refine ⟨minus,fun y hy => ?_⟩
    have lower := hx.2 y hy
    rw [map_sub] at lower ⊢
    rw [map_sub]
    linarith

/-- A contact at an extreme anchor contains the entire ruling chord
of this entry, for any supporting covector chosen at that anchor. -/
theorem GapNullBall.ruling_contact {Ω F a R} (S : GapNullBall Ω F a R)
    {x : Space 3} (hx : x ∈ ball a R) (ex : extremeOn Ω F x) (j : Fin 3)
    {p : Space 3 →L[ℝ] ℝ} (contact : x ∈ contactSet Ω (F j) p)
    {y : Space 3} (line : y ∈ gapRuling Ω (F j) x) (room : dist y x < R-dist x a) :
    y ∈ contactSet Ω (F j) p := by
  let d := y-x
  have yd : x+d=y := by dsimp [d]; abel
  have dn : ‖d‖ < R-dist x a := by simpa only [dist_eq_norm,d] using room
  have near : dist (x-d) x < R-dist x a := by simpa only [dist_eq_norm,sub_sub_cancel_left,norm_neg] using dn
  have D : d ∈ gapFlatSpace Ω (F j) x := AffineSubspace.mem_mk'.mp line
  have minus : x-d ∈ gapRuling Ω (F j) x := AffineSubspace.mem_mk'.mpr (by simpa using D)
  have into (z) (hz : dist z x < R-dist x a) : z ∈ Ω := S.contains
    (ball_subset_closedBall (show z ∈ ball a R from (dist_triangle z x a).trans_lt (by linarith)))
  obtain ⟨_,q,ch⟩ := S.flat_chord hx ex j
  have eq₁ := (ch y line room).2.1
  have eq₂ := (ch _ minus near).2.1
  have eq : F j (x+d)+F j (x-d)=2*F j x := by
    rw [yd,eq₁,eq₂,sub_sub_cancel_left,map_neg]; change _ + q d + (_ + -q d)=_; ring
  exact yd ▸ (gap_contact_symmetric contact (yd.symm ▸ into y room) (into _ near) eq).1

/-- If every interior point of a segment admits its axial direction,
there is one supporting plane for both endpoints. The endpoint flats
and the axial direction belong to the midpoint flat. -/
theorem gap_contact_across {Ω : Set (Space 3)} {f : Space 3 → ℝ}
    (ho : IsOpen Ω) (hf : ConvexOn ℝ Ω f) (m d : Space 3)
    (inside : ∀ t ∈ Icc (-1 : ℝ) 1, m+t • d ∈ Ω)
    (flat : ∀ t ∈ Ioo (-1 : ℝ) 1, d ∈ gapFlatSpace Ω f (m+t • d)) :
    ∃ p : Space 3 →L[ℝ] ℝ, m-d ∈ contactSet Ω f p ∧ m+d ∈ contactSet Ω f p ∧
      d ∈ gapFlatSpace Ω f m ∧
      gapFlatSpace Ω f (m-d) ≤ gapFlatSpace Ω f m ∧ gapFlatSpace Ω f (m+d) ≤ gapFlatSpace Ω f m := by
  have zero : m ∈ Ω := by simpa using inside 0 (by constructor <;> norm_num)
  obtain ⟨p,hp⟩ := subgradOn_nonempty ho hf zero
  let L (t : ℝ) := m+t • d
  have lc : Continuous L := by dsimp [L]; fun_prop
  let I := Icc (-1 : ℝ) 1
  have cl : closure (Ioo (-1 : ℝ) 1)=I := closure_Ioo (by norm_num)
  obtain ⟨A,B,eq⟩ := affine_on_preconnected_of_local (f := fun t => f (L t)) isPreconnected_Ioo
    (fun t (ht : t ∈ Ioo (-1 : ℝ) 1) => gap_affine_germ ho hf m d t (inside t ⟨ht.1.le,ht.2.le⟩) (flat t ht))
  have eqOn : EqOn (fun t => f (L t)) (fun t => A*t+B) (Ioo (-1 : ℝ) 1) := fun t ht => eq t ht
  have cont : ContinuousOn (fun t => f (L t)) I := (hf.continuousOn ho).comp lc.continuousOn (fun t ht => inside t ht)
  have full : EqOn (fun t => f (L t)) (fun t => A*t+B) I :=
    eqOn.of_subset_closure cont (by fun_prop) Ioo_subset_Icc_self cl.ge
  have left := full (show (-1 : ℝ) ∈ I by constructor <;> norm_num)
  have right := full (show (1 : ℝ) ∈ I by constructor <;> norm_num)
  have mid := full (show (0 : ℝ) ∈ I by constructor <;> norm_num)
  simp only [L,neg_smul,one_smul,← sub_eq_add_neg,zero_smul,add_zero,zero_mul,zero_add,mul_one,mul_neg_one] at left right mid
  have minus : m-d ∈ Ω := by simpa [sub_eq_add_neg] using inside (-1) (by constructor <;> norm_num)
  have plus : m+d ∈ Ω := by simpa using inside 1 (by constructor <;> norm_num)
  have cm : m ∈ contactSet Ω f p := ⟨zero,hp⟩
  obtain ⟨r,l⟩ := gap_contact_symmetric cm plus minus (by linarith)
  have fd : d ∈ gapFlatSpace Ω f m := by simpa using flat 0 (by constructor <;> norm_num)
  let C := contactSet Ω f p
  let cv := convex_contactSet hf p
  have space (z) (cz : z ∈ C) : gapFlatSpace Ω f z = lineGerms C cv z cz := by
    rw [gapFlatSpace,flatDirectionsOn_eq_lineGerms hf cz.1 cz.2,Submodule.span_eq]
  have germ : d ∈ lineGerms C cv m cm := space m cm ▸ fd
  refine ⟨p,l,r,fd,?_,?_⟩
  · rw [space _ l,space _ cm]
    exact lineGerms_le_of_mem_flatFace cv cm ⟨l,by simpa using germ⟩
  · rw [space _ r,space _ cm]
    exact lineGerms_le_of_mem_flatFace cv cm ⟨r,by simpa using germ⟩

end AFEquality.Parabolic
