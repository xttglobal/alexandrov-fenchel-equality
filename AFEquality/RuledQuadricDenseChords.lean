/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledQuadricRulingImages
import AFEquality.NormalFormUniformChords

/-! Closure of the flat-line incidences used for the quadric
patch. Extreme points need not form a closed set. The closed set used for
the limiting argument records a single fixed-length midpoint identity. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Metric Module Filter Parabolic Extrusion
open scoped Topology

theorem continuous_split_chart (T : Transformation) :
    Continuous (fun x : Space 3 => splitForm (T (x,1))) := by
  have c : Continuous (fun x : Space 3 => T (x,1)) :=
    T.toLinearMap.continuous_of_finiteDimensional.comp (continuous_id.prodMk continuous_const)
  unfold splitForm
  exact (c.snd.mul ((PiLp.continuous_apply 2 _ 2).comp c.fst)).sub
    (((PiLp.continuous_apply 2 _ 0).comp c.fst).mul ((PiLp.continuous_apply 2 _ 1).comp c.fst))

/-- In any affine chart, a segment of a split quadric extends to the entire
line. A positive and a negative parameter suffice along with the base point. -/
theorem split_line_of_germ (T : Transformation) (x d : Space 3)
    (germ : ∀ᶠ t : ℝ in 𝓝 0, splitForm (T (x+t • d,1))=0) :
    ∀ t : ℝ, splitForm (T (x+t • d,1))=0 := by
  let p := T (x,1)
  let q := T (d,0)
  let b := p.2*q.1 2+q.2*p.1 2-p.1 0*q.1 1-q.1 0*p.1 1
  have quad (t : ℝ) : splitForm (T (x+t • d,1)) = splitForm p+t*b+t^2*splitForm q := by
    have eq : ((x+t • d,1) : Homogeneous)=(x,1)+t • ((d,0) : Homogeneous) := Prod.ext rfl (by simp)
    rw [eq,map_add,map_smul]
    change splitForm (p+t • q)=_
    simp [splitForm,b,PiLp.add_apply,PiLp.smul_apply]
    ring
  have base := germ.self_of_nhds
  rw [quad] at base
  simp only [zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero] at base
  have nt : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
  obtain ⟨s,⟨hs,hn⟩,sp⟩ := (((germ.and (nt germ)).filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t from self_mem_nhdsWithin)).exists
  change splitForm (T (x+(-s) • d,1))=0 at hn
  rw [quad,base,zero_add] at hs hn
  have vanish : s^2*splitForm q=0 := by linarith [show (-s)*b= -(s*b) by ring,show (-s)^2*splitForm q=s^2*splitForm q by ring]
  have zq := (mul_eq_zero.mp vanish).resolve_left (pow_ne_zero _ sp.ne')
  have zb := (mul_eq_zero.mp (show s*b=0 by linarith)).resolve_left sp.ne'
  intro t
  simp [quad,base,zq,zb]

/-- Points admitting a unit flat chord of prescribed radius whose entire
line lies in the given split quadric form an ambient closed set. -/
theorem closed_quadric_chords (T : Transformation) {f : Space 3 → ℝ} (cf : Continuous f) (r : ℝ) :
    IsClosed {x : Space 3 | ∃ u : Sphere 3, midpointFlat f x u r ∧
      ∀ t : ℝ, splitForm (T (x+t • u.val,1))=0} := by
  let A := {p : Space 3 × Sphere 3 | midpointFlat f p.1 p.2 r}
  let C (t : ℝ) := {p : Space 3 × Sphere 3 | splitForm (T (p.1+t • p.2.val,1))=0}
  have ca : IsClosed A := by unfold A midpointFlat; apply isClosed_eq <;> fun_prop
  have cc (t) : IsClosed (C t) := isClosed_eq
    ((continuous_split_chart T).comp (continuous_fst.add ((continuous_subtype_val.comp continuous_snd).const_smul t))) continuous_const
  have eq : {x : Space 3 | ∃ u : Sphere 3, midpointFlat f x u r ∧ ∀ t : ℝ, splitForm (T (x+t • u.val,1))=0} =
      Prod.fst '' (A ∩ ⋂ t, C t) := by
    ext x
    simp only [mem_setOf_eq,Set.mem_image,Set.mem_inter_iff,Set.mem_iInter]
    constructor
    · rintro ⟨u,hu,all⟩
      exact ⟨(x,u),⟨hu,all⟩,rfl⟩
    · rintro ⟨⟨y,u⟩,⟨hu,all⟩,rfl⟩
      exact ⟨u,hu,all⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ (ca.inter (isClosed_iInter cc))

/-- Through a point of an arbitrary homogeneous split quadric, three
straight-line germs include a coincident pair in the original coordinates. -/
theorem pair_of_split_germs (T : Transformation) (x : Space 3)
    (d : Fin 3 → Space 3) (nz : ∀ j, d j ≠ 0)
    (germs : ∀ j, ∀ᶠ t : ℝ in 𝓝 0, splitForm (T (x+t • d j,1))=0) :
    (ℝ ∙ d 0)=(ℝ ∙ d 1) ∨ (ℝ ∙ d 0)=(ℝ ∙ d 2) ∨ (ℝ ∙ d 1)=(ℝ ∙ d 2) := by
  have qx : splitForm (T (x,1))=0 := by simpa using (germs 0).self_of_nhds
  obtain ⟨M,r,c,hr,_,pos,_,_,formula⟩ := normal_form_at_split T x qx
  let V := ball x r
  let y := chart M x
  have hx : x ∈ V := mem_ball_self hr
  have hy : y ∈ chart M '' V := ⟨x,hx,rfl⟩
  have qy : height y=0 := by simp [y,formula x hx,qx]
  let J := tangentEquiv M (pos hx)
  have lines (j) : ∀ᶠ t : ℝ in 𝓝 0, height (y+t • J (d j))=0 := by
    have cont : Continuous (fun t : ℝ => y+t • J (d j)) := by fun_prop
    have near : ∀ᶠ t : ℝ in 𝓝 0, y+t • J (d j) ∈ chart M '' V :=
      cont.tendsto 0 (by simpa using (open_image_chart M pos isOpen_ball).mem_nhds hy)
    filter_upwards [near] with t ht
    have e := chart_line_image M pos (pos hx) (d j)
    obtain ⟨w,⟨hw,s,hs⟩,eq⟩ := (e.symm ▸ (show y+t • J (d j) ∈ chart M '' V ∩ affineLine y (J (d j))
      from ⟨ht,t,rfl⟩))
    rw [← eq,formula w hw,hs,split_line_of_germ T x (d j) (germs j) s,mul_zero,zero_div]
  have back (a b : Space 3) (e : (ℝ ∙ J a)=(ℝ ∙ J b)) : (ℝ ∙ a)=(ℝ ∙ b) := by
    have h := congrArg (Submodule.map J.symm.toLinearMap) e
    simpa only [Submodule.map_span,Set.image_singleton,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] using h
  rcases pair_of_three_ruling_germs qy _ (fun j => J.map_ne_zero_iff.mpr (nz j)) lines with h|h|h
  · exact Or.inl (back _ _ h)
  · exact Or.inr (Or.inl (back _ _ h))
  · exact Or.inr (Or.inr (back _ _ h))

end AFEquality.RuledQuadric
