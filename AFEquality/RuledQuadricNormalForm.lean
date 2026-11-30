/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledQuadricProjective

/-! Explicit projective coordinates at every point of a one-sheeted hyperboloid.
The projective change can be followed by a translation along the paraboloid to
put any marked point at the origin. Both signs of the defining equation are tracked. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Metric Parabolic

def hyperboloidForm (x : Space 3) : ℝ := (x 0)^2 + (x 1)^2 - (x 2)^2 - 1

/-- Homogenization of an affine bijection. -/
def affineHomogeneous (A : Space 3 ≃ᵃ[ℝ] Space 3) : Transformation where
  toFun p := (A.linear p.1 + p.2 • A 0,p.2)
  invFun p := (A.linear.symm (p.1 - p.2 • A 0),p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by
    refine Prod.ext ?_ rfl
    simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul]
    abel
  map_smul' a p := by
    refine Prod.ext ?_ rfl
    simp [smul_add,smul_smul]

@[simp] theorem affineHomogeneous_at (A : Space 3 ≃ᵃ[ℝ] Space 3) (x : Space 3) :
    affineHomogeneous A (x,1) = (A x,1) := by
  refine Prod.ext ?_ rfl
  change A.linear x + (1:ℝ) • A 0 = A x
  simpa using (A.map_vadd (0 : Space 3) x).symm

/-- Coordinates with denominator 1 + e x₁. At least one sign has positive
denominator at any chosen point. -/
def hyperboloidChart (e : ℝ) (sign : e=1 ∨ e= -1) : Transformation where
  toFun p := (xyz (p.1 2 + p.1 1) (p.1 2 - p.1 1) (e*p.1 0-p.2), p.2+e*p.1 0)
  invFun p := (xyz (e*(p.2+p.1 2)/2) ((p.1 0-p.1 1)/2) ((p.1 0+p.1 1)/2), (p.2-p.1 2)/2)
  left_inv p := by
    rcases sign with rfl | rfl <;> ext i <;> try fin_cases i
    all_goals simp <;> ring
  right_inv p := by
    rcases sign with rfl | rfl <;> ext i <;> try fin_cases i
    all_goals simp <;> ring
  map_add' p q := by
    ext i <;> try fin_cases i
    all_goals simp [PiLp.add_apply] <;> ring
  map_smul' a p := by
    ext i <;> try fin_cases i
    all_goals simp [PiLp.smul_apply] <;> ring

/-- The affine shear of the graph that takes (s,t,st) to the origin. -/
def shear (s t : ℝ) : Transformation where
  toFun p := (xyz (p.1 0-s*p.2) (p.1 1-t*p.2) (p.1 2-s*p.1 1-t*p.1 0+s*t*p.2),p.2)
  invFun p := (xyz (p.1 0+s*p.2) (p.1 1+t*p.2) (p.1 2+s*p.1 1+t*p.1 0+s*t*p.2),p.2)
  left_inv p := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> simp <;> ring
  right_inv p := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> simp <;> ring
  map_add' p q := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> simp [PiLp.add_apply] <;> ring
  map_smul' a p := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> simp [PiLp.smul_apply] <;> ring

theorem weight_trans (M N : Transformation) {x : Space 3} (pos : x ∈ domain M) :
    weight (M.trans N) x = weight M x * weight N (chart M x) := by
  have h := congrArg (fun p : Homogeneous => (N p).2) (chart_homogeneous M (ne_of_gt pos))
  change weight N (chart M x) = _ at h
  rw [map_smul] at h
  change weight N (chart M x) = (weight M x)⁻¹ * weight (M.trans N) x at h
  rw [h,← mul_assoc,mul_inv_cancel₀ (ne_of_gt pos),one_mul]

theorem chart_trans (M N : Transformation) {x : Space 3} (pos : x ∈ domain M) :
    chart (M.trans N) x = chart N (chart M x) := by
  change (weight (M.trans N) x)⁻¹ • _ = (weight N (chart M x))⁻¹ • (N (chart M x,1)).1
  rw [weight_trans M N pos,chart_homogeneous M (ne_of_gt pos),map_smul]
  change (weight M x * weight N (chart M x))⁻¹ • _ =
    (weight N (chart M x))⁻¹ • ((weight M x)⁻¹ • _)
  rw [mul_inv_rev,smul_smul]
  rfl

@[simp] theorem weight_shear (s t : ℝ) (x : Space 3) : weight (shear s t) x = 1 := rfl

theorem chart_shear (s t : ℝ) (x : Space 3) :
    chart (shear s t) x = xyz (x 0-s) (x 1-t) (x 2-s*x 1-t*x 0+s*t) := by
  simp [chart,shear,weight]

theorem height_shear (s t : ℝ) (x : Space 3) : height (chart (shear s t) x) = height x := by
  rw [chart_shear]
  simp [height]
  ring

theorem height_hyperboloid (e : ℝ) (sign : e=1 ∨ e= -1) {x : Space 3}
    (pos : x ∈ domain (hyperboloidChart e sign)) :
    height (chart (hyperboloidChart e sign) x) =
      hyperboloidForm x / (weight (hyperboloidChart e sign) x)^2 := by
  change 0 < 1 + e*x 0 at pos
  rcases sign with rfl | rfl <;>
    simp [height,chart,weight,hyperboloidChart,hyperboloidForm,PiLp.smul_apply] at pos ⊢ <;>
    field_simp [pos.ne'] <;> ring

/-- The chart at a marked point works on a whole ball and on every subset
of that ball. It takes the quadric to z=xy and preserves the sign of height. -/
theorem normal_form_at_hyperboloid (A : Space 3 ≃ᵃ[ℝ] Space 3) (a : Space 3)
    (ha : hyperboloidForm (A a) = 0) :
    ∃ (M : Transformation) (r : ℝ), 0 < r ∧ ball a r ⊆ domain M ∧ chart M a = 0 ∧
      (∀ y ∈ ball a r, height (chart M y) = hyperboloidForm (A y) / (weight M y)^2) ∧
      ∀ U ⊆ ball a r, chart M '' (U ∩ {y | hyperboloidForm (A y) = 0}) =
        (chart M '' U) ∩ {x | height x = 0} := by
  classical
  let e : ℝ := if 0 ≤ A a 0 then 1 else -1
  have sign : e=1 ∨ e= -1 := by unfold e; split <;> simp
  let H := hyperboloidChart e sign
  let L := (affineHomogeneous A).trans H
  have wL (x : Space 3) : weight L x = weight H (A x) := by simp [weight,L]
  have cL (x : Space 3) : chart L x = chart H (A x) := by simp [chart,weight,L]
  have pos : a ∈ domain L := by
    change 0 < weight L a
    rw [wL]
    change 0 < 1+e*A a 0
    dsimp [e]
    split <;> linarith
  let p := chart L a
  let M := L.trans (shear (p 0) (p 1))
  obtain ⟨r,hr,inside⟩ := isOpen_iff.mp (open_domain L) a pos
  have wM (x : Space 3) (hx : x ∈ domain L) : weight M x = weight L x := by
    exact (weight_trans L _ hx).trans (mul_one _)
  have formula (x : Space 3) (hx : x ∈ domain L) :
      height (chart M x) = hyperboloidForm (A x) / (weight M x)^2 := by
    have pH : A x ∈ domain H := by
      change 0 < weight H (A x)
      rw [← wL]
      exact hx
    rw [show chart M x = _ from chart_trans L _ hx,height_shear,cL,height_hyperboloid e sign pH,wM x hx,wL]
  have hp : height p = 0 := by
    have h := formula a pos
    rwa [show chart M a = _ from chart_trans L _ pos,height_shear,ha,zero_div] at h
  have atA : chart M a = 0 := by
    rw [show chart M a = _ from chart_trans L _ pos,chart_shear]
    change xyz (p 0-p 0) (p 1-p 1) (p 2-p 0*p 1-p 1*p 0+p 0*p 1) = 0
    change p 2-p 0*p 1 = 0 at hp
    ext i
    fin_cases i <;> simp <;> linarith
  have dm : ball a r ⊆ domain M := fun x hx => by
    change 0 < weight M x
    rw [wM x (inside hx)]
    exact inside hx
  refine ⟨M,r,hr,dm,atA,fun x hx => formula x (inside hx),?_⟩
  intro U sub
  ext z
  constructor
  · rintro ⟨x,⟨hx,h0⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,by simpa [formula x (inside (sub hx)),show hyperboloidForm (A x)=0 from h0]⟩
  · rintro ⟨⟨x,hx,rfl⟩,h0⟩
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    change height (chart M x) = 0 at h0
    rw [formula x (inside (sub hx))] at h0
    exact (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero _ (ne_of_gt (dm (sub hx))))

end AFEquality.RuledQuadric
