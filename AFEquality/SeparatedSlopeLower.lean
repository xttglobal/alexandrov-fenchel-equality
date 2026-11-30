/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CoordinateBoxFaces
import AFEquality.OneAxisMass

/-! Lower slope-volume bound for a separated strongly tilted sum. The
base-coordinate curvature may be arbitrarily singular. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {z r : Fin 3 → ℝ}

private theorem scaled_end_margin {A : ℝ → ℝ} {z r l h d t p w : ℝ} (ht : 0<t)
    (marg : ∀ q∈Icc l h, A z+(-r)*q+d≤A (z-r) ∧ A z+r*q+d≤A (z+r))
    (hp : p∈Icc (t*l) (t*h)) (side : w=z-r ∨ w=z+r) :
    t*A z+(w-z)*p+t*d ≤ t*A w := by
  let q := p/t
  have hq : q∈Icc l h := ⟨(le_div_iff₀ ht).mpr (by linarith only [hp.1,mul_comm t l]),
    (div_le_iff₀ ht).mpr (by linarith only [hp.2,mul_comm t h])⟩
  have eq : t*q=p := by dsimp [q]; field_simp
  obtain ⟨lo,hi⟩ := marg q hq
  rcases side with rfl|rfl
  · nlinarith only [mul_le_mul_of_nonneg_left lo ht.le,congrArg (fun y : ℝ => r*y) eq]
  · nlinarith only [mul_le_mul_of_nonneg_left hi ht.le,congrArg (fun y : ℝ => r*y) eq]

/-- If G has a common open interval of tilts across the two middle faces,
and each one-coordinate potential has a strict bend at its own center,
the total slope volume is bounded below by a positive multiple of t². -/
theorem separated_slope_quadratic_growth {Ω D : Set (Space 3)} (op : IsOpen Ω) (rad : ∀ j, 0<r j)
    (inc : centeredBox z r ⊆ Ω) (inside : interior (centeredBox z r)⊆D)
    (dc : IsCompact (closure D)) (di : closure D⊆Ω) (A V : ℝ → ℝ) (G : Space 3 → ℝ)
    (cA : ConvexOn ℝ Ω (fun x => A (x 0))) (cV : ConvexOn ℝ Ω (fun x => V (x 2))) (cG : ConvexOn ℝ Ω G)
    (bendA : 2*A (z 0)<A (z 0-r 0)+A (z 0+r 0)) (bendV : 2*V (z 2)<V (z 2-r 2)+V (z 2+r 2))
    {lo hi : ℝ} (nonempty : lo<hi)
    (bendG : ∀ p∈Icc lo hi, ∀ x∈centeredBox z r, x 1=z 1-r 1 ∨ x 1=z 1+r 1 →
      G (boxReset z 1 x)+(x 1-z 1)*p<G x) :
    ∃ N c : ℝ, 0<c ∧ ∀ t : ℝ, N≤t →
      c*t^2 ≤ mongeAmpereMass Ω D (fun x => t*A (x 0)+t*V (x 2)+G x) := by
  obtain ⟨la,ha,da,pa,dpA,mA⟩ := strict_bend_tilt_interval (rad 0) bendA
  obtain ⟨lv,hv,dv,pv,dpV,mV⟩ := strict_bend_tilt_interval (rad 2) bendV
  obtain ⟨M,bd⟩ := (isCompact_coordinateBox (z-r) (z+r)).exists_bound_of_continuousOn ((cG.continuousOn op).mono inc)
  let C := (ha-la)*(hi-lo)*(hv-lv)
  let N := max (2*|M|/da) (2*|M|/dv)+1
  have mc : 0<C := mul_pos (mul_pos (sub_pos.mpr pa) (sub_pos.mpr nonempty)) (sub_pos.mpr pv)
  refine ⟨N,C,mc,?_⟩
  intro t ht
  have al : 2*|M|/da < t := lt_of_lt_of_le (lt_add_one _ |>.trans_le (add_le_add_left (le_max_left _ _) 1)) ht
  have vl : 2*|M|/dv < t := lt_of_lt_of_le (lt_add_one _ |>.trans_le (add_le_add_left (le_max_right _ _) 1)) ht
  have tp : 0<t := lt_of_le_of_lt (by positivity : 0≤2*|M|/da) al
  let l : Fin 3 → ℝ := ![t*la,lo,t*lv]
  let h : Fin 3 → ℝ := ![t*ha,hi,t*hv]
  have order : l≤h := by
    intro j
    fin_cases j
    · exact mul_le_mul_of_nonneg_left pa.le tp.le
    · exact nonempty.le
    · exact mul_le_mul_of_nonneg_left pv.le tp.le
  have prod : ∏ j, (h j-l j)=C*t^2 := by rw [Fin.prod_univ_three]; dsimp [C,l,h]; ring
  rw [← prod]
  have cv : ConvexOn ℝ Ω (fun x => t*A (x 0)+t*V (x 2)+G x) := ((cA.smul tp.le).add (cV.smul tp.le)).add cG
  apply box_mass_of_face_gaps op (fun j => (rad j).le) inc inside dc di cv l h order
  intro p hp x hx j face
  have err : G (boxReset z j x)-G x ≤ 2*|M| := by
    have one := bd (boxReset z j x) (boxReset_mem (fun k => (rad k).le) hx j)
    have two := bd x hx
    simp only [Real.norm_eq_abs] at one two
    linarith only [(abs_le.mp one).2,(abs_le.mp two).1,le_abs_self M]
  fin_cases j
  · change t*A (boxReset z 0 x 0)+t*V (boxReset z 0 x 2)+G (boxReset z 0 x)+(x 0-z 0)*p 0 < t*A (x 0)+t*V (x 2)+G x
    have bound := scaled_end_margin tp mA ⟨hp.1 0,hp.2 0⟩ face
    simp only [boxReset_same,boxReset_other _ (show (2:Fin 3)≠0 by decide)] 
    change G (boxReset z 0 x)-G x ≤ 2*|M| at err
    change t*A (z 0)+(x 0-z 0)*p 0+t*da ≤ t*A (x 0) at bound
    nlinarith only [bound,err,(div_lt_iff₀ dpA).mp al]
  · change t*A (boxReset z 1 x 0)+t*V (boxReset z 1 x 2)+G (boxReset z 1 x)+(x 1-z 1)*p 1 < t*A (x 0)+t*V (x 2)+G x
    have bound := bendG (p 1) ⟨hp.1 1,hp.2 1⟩ x hx face
    simp only [boxReset_other _ (show (0:Fin 3)≠1 by decide),boxReset_other _ (show (2:Fin 3)≠1 by decide)]
    linarith only [bound]
  · change t*A (boxReset z 2 x 0)+t*V (boxReset z 2 x 2)+G (boxReset z 2 x)+(x 2-z 2)*p 2 < t*A (x 0)+t*V (x 2)+G x
    have bound := scaled_end_margin tp mV ⟨hp.1 2,hp.2 2⟩ face
    simp only [boxReset_same,boxReset_other _ (show (0:Fin 3)≠2 by decide)]
    change G (boxReset z 2 x)-G x ≤ 2*|M| at err
    change t*V (z 2)+(x 2-z 2)*p 2+t*dv ≤ t*V (x 2) at bound
    nlinarith only [bound,err,(div_lt_iff₀ dpV).mp vl]

end AFEquality
