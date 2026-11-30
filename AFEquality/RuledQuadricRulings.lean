/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledQuadricNormalForm

/-! The two ruling directions and the open grid of the normalized quadric. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Metric Filter Parabolic
open scoped Topology

/-- A paraboloid in arbitrary affine coordinates can be centered by a global affine chart. -/
theorem normal_form_at_paraboloid (A : Space 3 ≃ᵃ[ℝ] Space 3) (a : Space 3)
    (ha : height (A a) = 0) :
    ∃ M : Transformation, (∀ x, weight M x = 1) ∧ chart M a = 0 ∧ ∀ x, height (chart M x) = height (A x) := by
  let p := A a
  let M := (affineHomogeneous A).trans (shear (p 0) (p 1))
  have pos (x : Space 3) : x ∈ domain (affineHomogeneous A) := by
    change 0 < (affineHomogeneous A (x,1)).2
    simp
  have c (x : Space 3) : chart M x = chart (shear (p 0) (p 1)) (A x) := by
    rw [show chart M x = _ from chart_trans _ _ (pos x)]
    simp [chart,weight]
  refine ⟨M,fun x => by simp [M,weight,shear],?_,fun x => (congrArg height (c x)).trans (height_shear ..)⟩
  rw [c,chart_shear]
  change xyz (p 0-p 0) (p 1-p 1) (p 2-p 0*p 1-p 1*p 0+p 0*p 1) = 0
  change p 2-p 0*p 1=0 at ha
  ext i
  fin_cases i <;> simp <;> linarith

/-- The final coordinate permutation lets either prescribed family be the
family with constant first coordinate. -/
def swapRulings : Transformation where
  toFun p := (xyz (p.1 1) (p.1 0) (p.1 2),p.2)
  invFun p := (xyz (p.1 1) (p.1 0) (p.1 2),p.2)
  left_inv p := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> simp
  right_inv p := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> simp
  map_add' p q := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> simp [PiLp.add_apply]
  map_smul' c p := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> simp [PiLp.smul_apply]

theorem swapRulings_grid (s t : ℝ) : chart swapRulings (gridPoint s t)=gridPoint t s := by
  simp [chart,weight,swapRulings,gridPoint,mul_comm]

theorem swapRulings_height (x : Space 3) : height (chart swapRulings x)=height x := by
  simp [chart,weight,swapRulings,height,mul_comm]

theorem height_line (x d : Space 3) (t : ℝ) :
    height (x+t • d) = height x+t*(d 2-x 0*d 1-x 1*d 0)-t^2*(d 0*d 1) := by
  simp [height,PiLp.add_apply,PiLp.smul_apply]
  ring

/-- Even a germ of a straight line in the graph belongs to a coordinate ruling. -/
theorem ruling_germ_iff {x : Space 3} (hx : height x=0) (d : Space 3) :
    (∀ᶠ t : ℝ in 𝓝 0, height (x+t • d)=0) ↔
      (d 0=0 ∧ d 2=x 0*d 1) ∨ (d 1=0 ∧ d 2=x 1*d 0) := by
  constructor
  · intro near
    have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
    obtain ⟨t,⟨h₁,h₂⟩,ht⟩ := (((near.and (neg near)).filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t from self_mem_nhdsWithin)).exists
    change height (x+(-t) • d)=0 at h₂
    rw [height_line,hx,zero_add] at h₁ h₂
    let b := d 2-x 0*d 1-x 1*d 0
    let q := d 0*d 1
    change t*b-t^2*q=0 at h₁
    change (-t)*b-(-t)^2*q=0 at h₂
    have v : t^2*q=0 := by linarith [show (-t)^2=t^2 by ring,show (-t)*b= -(t*b) by ring,
      show (-t)^2*q=t^2*q by ring]
    have quad := (mul_eq_zero.mp v).resolve_left (pow_ne_zero _ ht.ne')
    have lin : b=0 := (mul_eq_zero.mp (show t*b=0 by linarith)).resolve_left ht.ne'
    rcases mul_eq_zero.mp quad with h | h
    · exact Or.inl ⟨h,by simpa [b,h,sub_eq_zero] using lin⟩
    · exact Or.inr ⟨h,by simpa [b,h,sub_eq_zero] using lin⟩
  · intro h
    apply Eventually.of_forall
    intro t
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [height_line,hx,h₁,h₂]

/-- The two alternatives in the ruling test extend to complete affine lines. -/
theorem ruling_germ_iff_line {x : Space 3} (hx : height x=0) (d : Space 3) :
    (∀ᶠ t : ℝ in 𝓝 0, height (x+t • d)=0) ↔ ∀ t : ℝ, height (x+t • d)=0 := by
  constructor
  · intro h t
    rcases (ruling_germ_iff hx d).mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [height_line,hx,h₁,h₂]
  · exact Eventually.of_forall

/-- The span of any nonzero line germ is one of the two ruling directions. -/
theorem ruling_span_choice {x d : Space 3} (hx : height x=0) (nz : d ≠ 0)
    (line : ∀ᶠ t : ℝ in 𝓝 0, height (x+t • d)=0) :
    (ℝ ∙ d) = ℝ ∙ xyz 0 1 (x 0) ∨ (ℝ ∙ d) = ℝ ∙ xyz 1 0 (x 1) := by
  rcases (ruling_germ_iff hx d).mp line with ⟨a,b⟩ | ⟨a,b⟩
  · have e : d = d 1 • xyz 0 1 (x 0) := by
      ext i
      fin_cases i <;> simp [a,b,PiLp.smul_apply,mul_comm]
    have s : d 1 ≠ 0 := fun h => nz (by simpa [h] using e)
    exact Or.inl ((congrArg (fun w : Space 3 => ℝ ∙ w) e).trans (Submodule.span_singleton_smul_eq s.isUnit _))
  · have e : d = d 0 • xyz 1 0 (x 1) := by
      ext i
      fin_cases i <;> simp [a,b,PiLp.smul_apply,mul_comm]
    have s : d 0 ≠ 0 := fun h => nz (by simpa [h] using e)
    exact Or.inr ((congrArg (fun w : Space 3 => ℝ ∙ w) e).trans (Submodule.span_singleton_smul_eq s.isUnit _))

/-- The geometric contradiction excluding three distinct rulings. Three
nonzero straight germs in the same quadric cannot give three different lines
at the point. -/
theorem pair_of_three_ruling_germs {x : Space 3} (hx : height x=0)
    (d : Fin 3 → Space 3) (nz : ∀ j, d j ≠ 0)
    (line : ∀ j, ∀ᶠ t : ℝ in 𝓝 0, height (x+t • d j)=0) :
    (ℝ ∙ d 0) = ℝ ∙ d 1 ∨ (ℝ ∙ d 0) = ℝ ∙ d 2 ∨ (ℝ ∙ d 1) = ℝ ∙ d 2 := by
  have choices (j) := ruling_span_choice hx (nz j) (line j)
  rcases choices 0 with h₀|h₀ <;> rcases choices 1 with h₁|h₁ <;>
    rcases choices 2 with h₂|h₂ <;> simp [h₀,h₁,h₂]

/-- The open normalized chart contains a grid square centered at the marked point. -/
theorem grid_square {U : Set (Space 3)} (hu : IsOpen U) (z : 0 ∈ U) :
    ∃ r : ℝ, 0<r ∧ ∀ s t : ℝ, |s|<r → |t|<r → gridPoint s t ∈ U := by
  let G (p : ℝ × ℝ) := gridPoint p.1 p.2
  have cont : Continuous G := by unfold G gridPoint xyz; fun_prop
  have zero : G (0,0) ∈ U := by simpa [G,gridPoint,xyz] using z
  obtain ⟨A,hA,B,hB,inside⟩ := mem_nhds_prod_iff.mp ((cont.tendsto (0,0)) (hu.mem_nhds zero))
  obtain ⟨a,pa,ha⟩ := Metric.mem_nhds_iff.mp hA
  obtain ⟨b,pb,hb⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨min a b,lt_min pa pb,fun s t hs ht => inside (a := (s,t)) ⟨ha ?_,hb ?_⟩⟩
  · simpa [Metric.mem_ball,Real.dist_eq] using hs.trans_le (min_le_left a b)
  · simpa [Metric.mem_ball,Real.dist_eq] using ht.trans_le (min_le_right a b)

end AFEquality.RuledQuadric

