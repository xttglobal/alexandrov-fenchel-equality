/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FlatPlaneBodies

/-! The comparison-supported hull forces both ends of a one-dimensional
flat through the center of a chart sphere. After a one-sided splitting,
this excludes a partner contact plane transverse to the base line. -/

noncomputable section
namespace AFEquality.Extrusion
open Set Metric MeasureTheory Module Parabolic

theorem negative_endpoint_of_spherical_contacts {f : Space 3 → ℝ} (cv : ConvexOn ℝ univ f)
    (x : Space 3) {s : ℝ} (hs : 0<s) (v : Sphere 3)
    (line : symmetricFlatDirections f x ⊆ (ℝ ∙ v.val : Submodule ℝ (Space 3)))
    {S : Set (Space 3)} {p : Space 3 →L[ℝ] ℝ}
    (hull : x ∈ convexHull ℝ ((sphere x s ∩ S) ∩ contactSet univ f p)) :
    x-s • v.val ∈ S := by
  classical
  obtain ⟨ι,hi,z,w,vertex,_,pos,sum,bar⟩ := eq_pos_convex_span_of_mem_convexHull hull
  have points (j) := vertex (mem_range_self j)
  have direction (j) := line (positive_contact_vertex_flat cv z (fun k => (points k).2) w (fun k => (pos k).le) sum bar (pos j))
  have unit := mem_sphere_zero_iff_norm.mp v.property
  by_contra absent
  have unique (j) : z j=x+s • v.val := by
    obtain ⟨t,eq⟩ := Submodule.mem_span_singleton.mp (direction j)
    have size : ‖z j-x‖=s := (dist_eq_norm (z j) x).symm.trans (points j).1.1
    rw [← eq,norm_smul,unit,mul_one,Real.norm_eq_abs] at size
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht] at size
      rw [size] at eq
      calc
        z j = x+(z j-x) := by abel
        _ = _ := by rw [← eq]
    · rw [abs_of_neg (lt_of_not_ge ht)] at size
      have neg : t= -s := by linarith
      rw [neg,neg_smul] at eq
      exfalso
      apply absent
      have same : z j=x-s • v.val := calc
        z j = x+(z j-x) := by abel
        _ = _ := by rw [← eq]; abel
      rw [← same]
      exact (points j).1.2
  have all : x+s • v.val=x := by simpa only [unique,← Finset.sum_smul,sum,one_smul] using bar
  have vanished : s • v.val=0 := add_left_cancel (all.trans (add_zero x).symm)
  have contradiction := congrArg norm vanished
  rw [norm_smul,unit,mul_one,Real.norm_of_nonneg hs.le,norm_zero] at contradiction
  exact hs.ne' contradiction

theorem negative_flat_endpoint_in_support (i : Fin 4) (K : Body 4) (C : Fin 2 → Body 4)
    (x : Space 3) {s : ℝ} (hs : 0<s) (v : Sphere 3)
    (line : symmetricFlatDirections (chartFunction i K) x ⊆ (ℝ ∙ v.val : Submodule ℝ (Space 3)))
    (zero : (mixedAreaMeasure (Fin.cons K C)).toMeasure (gnomonic i '' ball x s)=0)
    (mem : gnomonic i x ∈ (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support) :
    gnomonic i (x-s • v.val) ∈ (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support := by
  obtain ⟨p,hp⟩ := subgradOn_nonempty isOpen_univ (convexOn_chartFunction i K) (mem_univ x)
  exact negative_endpoint_of_spherical_contacts (convexOn_chartFunction i K) x hs v line
    (mixed_contact_hull_on_chart_sphere i K C x x (mem_ball_self hs) zero mem hp)

/-- A common planar flat of two partners is excluded already by the
affinity of either single partner on the plane. The hypothesis on the
base entry and its comparison support is exactly the chord conclusion
for the base ruling, localized to an arbitrary ball. -/
theorem exclude_transverse_partner_plane (i : Fin 4) (K L J : Body 4) (a : Space 3)
    {R : ℝ} (hR : 0<R) (v : Sphere 3) {Ω : Set (Space 3)} (ho : IsOpen Ω)
    (cv : Convex ℝ Ω) (inside : closedBall a R ⊆ Ω)
    (n p : Space 3 →L[ℝ] ℝ) (c : ℝ)
    (minor : ∀ x ∈ Ω, p x+c ≤ chartFunction i L x)
    (flat : ∀ x ∈ Ω, n x=n a → chartFunction i L x=p x+c)
    (nullity : (mixedAreaMeasure (![K,L,J] : Fin 3 → Body 4)).toMeasure (gnomonic i '' ball a R)=0)
    (chord : ∀ t : ℝ, |t|<R →
      gnomonic i (a+t • v.val) ∈ (mixedAreaMeasure (![ballBody _,L,J] : Fin 3 → Body 4)).toMeasure.support ∧
      symmetricFlatDirections (chartFunction i K) (a+t • v.val) ⊆ (ℝ ∙ v.val : Submodule ℝ (Space 3))) :
    n v.val=0 := by
  let t := R/4
  let x := a+t • v.val
  let z := a-t • v.val
  have ht : 0<t := by dsimp [t]; positivity
  have lt : |t|<R := by rw [abs_of_pos ht]; dsimp [t]; linarith
  have nv := mem_sphere_zero_iff_norm.mp v.property
  have dx : dist x a=t := by simp [x,dist_eq_norm,norm_smul,nv,Real.norm_of_nonneg ht.le]
  have dz : dist z a=t := by simp [z,dist_eq_norm,norm_smul,nv,Real.norm_of_nonneg ht.le,sub_eq_add_neg]
  have hx : x ∈ ball a R := by rw [mem_ball,dx]; dsimp [t]; linarith
  have hz : z ∈ ball a R := by rw [mem_ball,dz]; dsimp [t]; linarith
  have sub : ball x (2*t) ⊆ ball a R := by
    intro y hy
    have le := dist_triangle y x a
    have d : dist y x < 2*t := hy
    rw [dx] at le
    change dist y a<R
    dsimp [t] at le d
    linarith
  have cross (m : Space 3 →L[ℝ] ℝ) (positive : 0<m v.val)
      (seam : ∀ y ∈ Ω, m y=m a → chartFunction i L y=p y+c) : False := by
    obtain ⟨P,zero,side⟩ := one_sided_partner_body i K L J a hR ho cv inside m p (m a) c minor seam nullity
    have high : m a<m x := by simp [x,mul_pos ht positive]
    have low : m z<m a := by simp [z,mul_pos ht positive]
    have atX := ((side x hx).1 high).mpr (chord t lt).1
    have atZ := negative_flat_endpoint_in_support i K (![P,J] : Fin 2 → Body 4) x (show 0<2*t by positivity) v
      (chord t lt).2 (measure_mono_null (image_mono sub) zero) atX
    have eq : x-(2*t) • v.val=z := by dsimp [x,z]; module
    rw [eq] at atZ
    exact (side z hz).2 low atZ
  rcases lt_trichotomy (n v.val) 0 with neg | eq | pos
  · exact (cross (-n) (by simpa using neg) (fun y hy e => flat y hy (neg_injective e))).elim
  · exact eq
  · exact (cross n pos flat).elim

end AFEquality.Extrusion
