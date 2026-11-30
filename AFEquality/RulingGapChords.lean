/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapSegments

/-! Closed-ball chords and their Hausdorff convergence. -/
noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology RealInnerProductSpace

def ballLineChord (R : ℝ) (x : Space 3) (v : Sphere 3) : Set (Space 3) :=
  {p ∈ closedBall (0 : Space 3) R | ∃ t : ℝ, p = x+t • v.val}

private def chordCenter (x : Space 3) (v : Sphere 3) := x-⟪x,v.val⟫ • v.val

private def chordRadius (R : ℝ) (x : Space 3) (v : Sphere 3) :=
  √(⟪x,v.val⟫^2 + R^2 - ‖x‖^2)

private theorem norm_on_line (x : Space 3) (v : Sphere 3) (t : ℝ) :
    ‖x+t • v.val‖^2 = ‖x‖^2+2*t*⟪x,v.val⟫+t^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp v.property,
    mul_one,sq_abs]
  ring

private theorem radius_sq {x : Space 3} {R : ℝ} (inner : x ∈ ball (0 : Space 3) R) (v : Sphere 3) :
    0 < chordRadius R x v ∧ (chordRadius R x v)^2 = ⟪x,v.val⟫^2+R^2-‖x‖^2 := by
  have below := mem_ball_zero_iff.mp inner
  have rad : 0 < ⟪x,v.val⟫^2+R^2-‖x‖^2 := by
    nlinarith only [sq_nonneg ⟪x,v.val⟫,sq_lt_sq' (by linarith [norm_nonneg x] : -R < ‖x‖) below]
  exact ⟨Real.sqrt_pos.mpr rad,Real.sq_sqrt rad.le⟩

private theorem chord_image {x : Space 3} {R : ℝ} (inner : x ∈ ball (0 : Space 3) R) (v : Sphere 3) :
    ballLineChord R x v =
    (fun s : ℝ => chordCenter x v+s • (chordRadius R x v • v.val)) '' Icc (-1) 1 := by
  let a := ⟪x,v.val⟫
  let r := chordRadius R x v
  obtain ⟨pos,square⟩ := radius_sq inner v
  have hr : 0 < r := pos
  have xR := mem_ball_zero_iff.mp inner
  have Rpos : 0 < R := (norm_nonneg _).trans_lt xR
  have form (s : ℝ) : chordCenter x v+s • (r • v.val) = x+(s*r-a) • v.val := by
    dsimp [chordCenter,a]; module
  ext p
  constructor
  · rintro ⟨inside,t,rfl⟩
    have norm := mem_closedBall_zero_iff.mp inside
    have bound : (t+a)^2 ≤ r^2 := by
      dsimp only [a,r]
      nlinarith only [sq_le_sq' (by linarith [norm_nonneg (x+t • v.val)] : -R ≤ ‖x+t • v.val‖) norm,
        square,norm_on_line x v t]
    have ab := abs_le_of_sq_le_sq bound hr.le
    refine ⟨(t+a)/r,⟨(le_div_iff₀ hr).mpr (by linarith [(abs_le.mp ab).1]),
      (div_le_one hr).mpr (abs_le.mp ab).2⟩,?_⟩
    change chordCenter x v+((t+a)/r) • (r • v.val) = _
    rw [form,div_mul_cancel₀ _ hr.ne',add_sub_cancel_right]
  · rintro ⟨s,hs,rfl⟩
    change chordCenter x v+s • (r • v.val) ∈ ballLineChord R x v
    rw [form]
    refine ⟨mem_closedBall_zero_iff.mpr ?_,⟨_,rfl⟩⟩
    have ab := abs_le.mpr hs
    have ub : |s*r| ≤ r := by rw [abs_mul,abs_of_pos hr]; nlinarith only [mul_le_mul_of_nonneg_right ab hr.le]
    have normBound : ‖x+(s*r-a) • v.val‖^2 ≤ R^2 := by
      rw [norm_on_line]
      change ‖x‖^2+2*(s*r-a)*a+(s*r-a)^2 ≤ R^2
      have sq : (s*r)^2 ≤ r^2 := sq_le_sq' (abs_le.mp ub).1 (abs_le.mp ub).2
      dsimp [r,a] at sq ⊢
      nlinarith only [sq,square]
    exact (abs_le_of_sq_le_sq normBound Rpos.le) |>.trans' (le_abs_self _)

private theorem chord_distance_bound {R : ℝ} {x y : Space 3} (xin : x ∈ ball (0 : Space 3) R)
    (yin : y ∈ ball (0 : Space 3) R) (v w : Sphere 3) :
    hausdorffDist (ballLineChord R x v) (ballLineChord R y w) ≤
      dist (chordCenter x v) (chordCenter y w)+
      dist (chordRadius R x v • v.val) (chordRadius R y w • w.val) := by
  rw [chord_image xin v,chord_image yin w]
  generalize chordCenter x v=A
  generalize chordCenter y w=B
  generalize chordRadius R x v • v.val=U
  generalize chordRadius R y w • w.val=V
  have bound (A B U V : Space 3) {s : ℝ} (hs : s ∈ Icc (-1) 1) :
      dist (A+s • U) (B+s • V) ≤ dist A B + dist U V := by
    apply (dist_add_add_le _ _ _ _).trans
    apply add_le_add_right
    rw [dist_smul₀,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr hs) dist_nonneg).trans_eq (one_mul _)
  apply hausdorffDist_le_of_mem_dist (add_nonneg dist_nonneg dist_nonneg)
  · rintro _ ⟨s,hs,rfl⟩
    exact ⟨_,⟨s,hs,rfl⟩,bound A B U V hs⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact ⟨_,⟨s,hs,rfl⟩,by simpa only [dist_comm B A,dist_comm V U] using bound B A V U hs⟩

/-- Moving a line and its interior anchor continuously moves its
two endpoints and hence its entire closed chord in Hausdorff distance. -/
theorem tendsto_ball_line_chords {R : ℝ} {X : ℕ → Space 3} {x : Space 3} {V : ℕ → Sphere 3} {v : Sphere 3}
    (seq : ∀ n, X n ∈ ball (0 : Space 3) R) (inside : x ∈ ball (0 : Space 3) R)
    (cx : Tendsto X atTop (𝓝 x)) (cv : Tendsto V atTop (𝓝 v)) :
    Tendsto (fun n => hausdorffDist (ballLineChord R (X n) (V n)) (ballLineChord R x v)) atTop (𝓝 0) := by
  have c₁ : Continuous (fun p : Space 3 × Sphere 3 => chordCenter p.1 p.2) := by unfold chordCenter; fun_prop
  have c₂ : Continuous (fun p : Space 3 × Sphere 3 => chordRadius R p.1 p.2 • p.2.val) := by unfold chordRadius; fun_prop
  have pair := cx.prodMk_nhds cv
  have c := (c₁.tendsto (x,v)).comp pair
  have t := (c₂.tendsto (x,v)).comp pair
  apply squeeze_zero (fun _ => hausdorffDist_nonneg) (fun n => chord_distance_bound (seq n) inside (V n) v)
  have d₁ := c.dist (tendsto_const_nhds (x := chordCenter x v) (f := atTop (α := ℕ)))
  have d₂ := t.dist (tendsto_const_nhds (x := chordRadius R x v • v.val) (f := atTop (α := ℕ)))
  simpa only [Function.comp_apply,dist_self,zero_add] using d₁.add d₂

end AFEquality.Parabolic
