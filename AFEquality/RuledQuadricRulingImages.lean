/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledQuadricSkewLines
import AFEquality.RuledQuadricRulings
import AFEquality.RuledQuadricFlatTransport

/-! Projective identification of line pieces with the two labelled
coordinate rulings of the graph. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Filter Parabolic
open scoped Topology

theorem chart_line_image (M : Transformation) {V : Set (Space 3)} (pos : V ⊆ domain M)
    {a : Space 3} (ha : a ∈ domain M) (d : Space 3) :
    chart M '' (V ∩ affineLine a d) = (chart M '' V) ∩ affineLine (chart M a) (tangent M a d) := by
  ext z
  constructor
  · rintro ⟨x,⟨hx,⟨t,rfl⟩⟩,rfl⟩
    exact ⟨⟨_,hx,rfl⟩,_,chart_line M ha d (pos hx)⟩
  · rintro ⟨⟨x,hx,rfl⟩,⟨t,eq⟩⟩
    have h := chart_mem_inverse M (pos hx)
    rw [eq] at h
    have back := chart_line M.symm (chart_mem_inverse M ha) (tangent M a d) h
    rw [← eq,chart_inverse M (ne_of_gt (pos hx)),chart_inverse M (ne_of_gt ha),tangent_inverse M ha] at back
    exact ⟨x,⟨hx,_,back⟩,rfl⟩

private theorem const_first {x d : Space 3} (hq : height x=0) (nz : d ≠ 0)
    (h₁ : d 0=0) (h₂ : d 2=x 0*d 1) :
    affineLine x d = range (gridPoint (x 0)) := by
  have dn : d 1≠0 := by
    intro h
    apply nz
    ext i
    fin_cases i <;> simp [h₁,h₂,h]
  have z : x 2=x 0*x 1 := sub_eq_zero.mp hq
  have eq (t : ℝ) : x+t • d = gridPoint (x 0) (x 1+t*d 1) := by
    ext i
    fin_cases i <;> simp [gridPoint,PiLp.add_apply,PiLp.smul_apply,h₁,h₂,z] <;> ring
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,(eq t).symm⟩
  · rintro ⟨s,rfl⟩
    exact ⟨(s-x 1)/d 1,by rw [eq,div_mul_cancel₀ _ dn,show x 1 + (s-x 1)=s by ring]⟩

private theorem const_second {x d : Space 3} (hq : height x=0) (nz : d ≠ 0)
    (h₁ : d 1=0) (h₂ : d 2=x 1*d 0) :
    affineLine x d = range (fun s => gridPoint s (x 1)) := by
  have dn : d 0≠0 := by
    intro h
    apply nz
    ext i
    fin_cases i <;> simp [h₁,h₂,h]
  have z : x 2=x 0*x 1 := sub_eq_zero.mp hq
  have eq (t : ℝ) : x+t • d = gridPoint (x 0+t*d 0) (x 1) := by
    ext i
    fin_cases i <;> simp [gridPoint,PiLp.add_apply,PiLp.smul_apply,h₁,h₂,z] <;> ring
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,(eq t).symm⟩
  · rintro ⟨s,rfl⟩
    exact ⟨(s-x 0)/d 0,by rw [eq,div_mul_cancel₀ _ dn,show x 0 + (s-x 0)=s by ring]⟩

/-- Every nondegenerate line through a point of an open projective chart
that is locally carried into the graph is carried exactly onto the part
of one graph ruling inside that chart. -/
theorem image_is_coordinate_ruling (M : Transformation) {V : Set (Space 3)}
    (hv : IsOpen V) (pos : V ⊆ domain M) {a : Space 3} (ha : a ∈ V) {d : Space 3} (nz : d ≠ 0)
    (quad : ∀ y ∈ V ∩ affineLine a d, height (chart M y)=0) :
    let p := chart M a
    let image := chart M '' (V ∩ affineLine a d)
    image=(chart M '' V) ∩ range (gridPoint (p 0)) ∨
      image=(chart M '' V) ∩ range (fun s => gridPoint s (p 1)) := by
  let p := chart M a
  let v := tangent M a d
  have line := chart_line_image M pos (pos ha) d
  have pv : p ∈ chart M '' V := ⟨a,ha,rfl⟩
  have atA : a ∈ affineLine a d := ⟨0,by simp⟩
  have q : height p=0 := quad a ⟨ha,atA⟩
  have vn : v ≠ 0 := (tangentEquiv M (pos ha)).map_ne_zero_iff.mpr nz
  have c : Continuous (fun t : ℝ => p+t • v) := by fun_prop
  have n : ∀ᶠ t : ℝ in 𝓝 0, p+t • v ∈ chart M '' V :=
    (c.tendsto 0) (by simpa using (open_image_chart M pos hv).mem_nhds pv)
  have germ : ∀ᶠ t : ℝ in 𝓝 0, height (p+t • v)=0 := by
    filter_upwards [n] with t ht
    have hit : p+t • v ∈ (chart M '' V) ∩ affineLine p v := ⟨ht,t,rfl⟩
    obtain ⟨y,hy,eq⟩ := line.symm ▸ hit
    exact eq ▸ quad y hy
  rcases (ruling_germ_iff q v).mp germ with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl (line.trans (congrArg ((chart M '' V) ∩ ·) (const_first q vn h₁ h₂)))
  · exact Or.inr (line.trans (congrArg ((chart M '' V) ∩ ·) (const_second q vn h₁ h₂)))

/-- Homogeneous points of the first ruling with coordinate s. Points with
last coordinate zero record the direction at infinity. -/
def firstRuling (s : ℝ) := {p : Homogeneous | p.1 0=s*p.2 ∧ p.1 2=s*p.1 1}

def secondRuling (t : ℝ) := {p : Homogeneous | p.1 1=t*p.2 ∧ p.1 2=t*p.1 0}

theorem intersect_first_rulings {s t : ℝ} (st : s ≠ t) {p : Homogeneous}
    (hs : p ∈ firstRuling s) (ht : p ∈ firstRuling t) : p=0 := by
  have w := (mul_eq_mul_right_iff.mp (hs.1.symm.trans ht.1)).resolve_left st
  have y := (mul_eq_mul_right_iff.mp (hs.2.symm.trans ht.2)).resolve_left st
  refine Prod.ext ?_ w
  ext i
  fin_cases i <;> simp [hs.1,hs.2,w,y]

theorem intersect_second_rulings {s t : ℝ} (st : s ≠ t) {p : Homogeneous}
    (hs : p ∈ secondRuling s) (ht : p ∈ secondRuling t) : p=0 := by
  have w := (mul_eq_mul_right_iff.mp (hs.1.symm.trans ht.1)).resolve_left st
  have x := (mul_eq_mul_right_iff.mp (hs.2.symm.trans ht.2)).resolve_left st
  refine Prod.ext ?_ w
  ext i
  fin_cases i <;> simp [hs.1,hs.2,w,x]

theorem intersect_opposite_rulings (s t : ℝ) :
    (gridPoint s t,1) ∈ firstRuling s ∩ secondRuling t := by
  simp [firstRuling,secondRuling,gridPoint,mul_comm]

/-- Distinct coplanar projective lines of a quadric have opposite ruling
types. A single fixed line thus identifies the opposite family throughout
a patch, including pairs whose affine intersection is at infinity. -/
theorem opposite_family_of_incidence {L K : Set Homogeneous}
    (classL : (∃ s, L=firstRuling s) ∨ ∃ t, L=secondRuling t)
    (classK : (∃ s, K=firstRuling s) ∨ ∃ t, K=secondRuling t) (distinct : L ≠ K)
    (crossing : ∃ p ∈ L ∩ K, p ≠ 0) :
    (∃ s t, L=firstRuling s ∧ K=secondRuling t) ∨
      ∃ s t, L=secondRuling s ∧ K=firstRuling t := by
  obtain ⟨p,⟨hp,hq⟩,nz⟩ := crossing
  rcases classL with ⟨s,rfl⟩ | ⟨s,rfl⟩ <;> rcases classK with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · exact (nz (intersect_first_rulings (fun h => distinct (congrArg firstRuling h)) hp hq)).elim
  · exact Or.inl ⟨s,t,rfl,rfl⟩
  · exact Or.inr ⟨s,t,rfl,rfl⟩
  · exact (nz (intersect_second_rulings (fun h => distinct (congrArg secondRuling h)) hp hq)).elim

end AFEquality.RuledQuadric

