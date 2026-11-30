/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawContinuity
import AFEquality.GapLengthAxes

/-! The projective line field in slope coordinates. In an
orthonormal page frame these give the two slopes of each ruling graph. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module RuledQuadric
open scoped Topology

private instance : Nonempty (Sphere 3) :=
  ⟨SubspaceProduct.unitDirection (xyz 1 0 0) (by intro h; have e := congrArg (fun z : Space 3 => z 0) h; simpa using e)⟩

def gapUnit (T : Submodule ℝ (Space 3)) : Sphere 3 := Classical.epsilon (fun u : Sphere 3 => u.val ∈ T)

theorem gapUnit_mem {T : Submodule ℝ (Space 3)} (rank : finrank ℝ T=1) : (gapUnit T).val ∈ T := by
  obtain ⟨d,hd,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show T≠⊥ by
    intro eq; rw [eq,finrank_bot] at rank; omega)
  exact Classical.epsilon_spec (p := fun u : Sphere 3 => u.val ∈ T)
    ⟨SubspaceProduct.unitDirection d nz,T.smul_mem _ hd⟩

def gapCoordinateSlope (Ω : Set (Space 3)) (f : Space 3 → ℝ) (x : Space 3)
    (axes : Space 3 ≃ₗᵢ[ℝ] Space 3) (i k : Fin 3) :=
  let d := axes.symm (gapUnit (gapFlatSpace Ω f x)).val
  d i / d k

/-- No choice of orientation is needed to obtain continuous slopes in
a Euclidean frame. The denominator need only be nonzero at the base. -/
theorem GapNullBall.slope_continuity {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x ∈ ball a R) (ex : extremeOn Ω F x) (j : Fin 3) (axes : Space 3 ≃ₗᵢ[ℝ] Space 3)
    (i k : Fin 3) (nonzero : axes.symm (gapUnit (gapFlatSpace Ω (F j) x)).val k ≠ 0) :
    ContinuousWithinAt (fun z => gapCoordinateSlope Ω (F j) z axes i k) {z | extremeOn Ω F z} x := by
  let T := gapFlatSpace Ω (F j) x
  let v := gapUnit T
  let c (n : Fin 3) (u : Sphere 3) : ℝ := axes.symm u.val n
  let slope (u : Sphere 3) := c i u/c k u
  have cc (n : Fin 3) : Continuous (c n) := (PiLp.continuous_apply 2 _ n).comp
    (axes.symm.continuous.comp continuous_subtype_val)
  have rk : finrank ℝ T=1 := (S.flat_chord hx ex j).1
  have vn : v.val ≠ 0 := fun e => by simpa [e] using mem_sphere_zero_iff_norm.mp v.property
  have span : ℝ ∙ v.val = T := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr (gapUnit_mem rk)) (by rw [rk,finrank_span_singleton vn])
  apply Metric.continuousWithinAt_iff.mpr
  intro ε ep
  let W := {u : Sphere 3 | c k u ≠ 0} ∩ slope ⁻¹' ball (slope v) ε
  have op : IsOpen W := by
    have domain : IsOpen {u : Sphere 3 | c k u ≠ 0} := isOpen_ne_fun (cc k) continuous_const
    exact ((cc i).continuousOn.div (cc k).continuousOn (fun _ h => h)).isOpen_inter_preimage domain isOpen_ball
  have around (u : Sphere 3) (hu : u.val ∈ T) : u ∈ W := by
    obtain ⟨t,eq⟩ := Submodule.mem_span_singleton.mp (span.symm ▸ hu)
    have tn : t ≠ 0 := by
      rintro rfl
      have zero : u.val=0 := by simpa using eq.symm
      simpa [zero] using mem_sphere_zero_iff_norm.mp u.property
    have val (n) : c n u=t*c n v := by simp only [c,← eq,map_smul,PiLp.smul_apply,smul_eq_mul]
    have nz : c k v ≠ 0 := nonzero
    have same : slope u=slope v := by dsimp [slope]; rw [val i,val k]; field_simp
    refine ⟨show c k u ≠ 0 from (val k).symm ▸ mul_ne_zero tn nz,?_⟩
    change slope u ∈ ball (slope v) ε
    rw [same]; exact mem_ball_self ep
  have near := S.direction_continuity hx ex j op around
  obtain ⟨δ,dp,locality⟩ := Metric.mem_nhds_iff.mp (near.and (isOpen_ball.mem_nhds hx))
  refine ⟨δ,dp,?_⟩
  intro z hz small
  obtain ⟨good,zb⟩ := locality (mem_ball.mpr small)
  exact (good hz _ (gapUnit_mem (S.flat_chord zb hz j).1)).2

theorem GapNullBall.graphable_near {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x ∈ ball a R) (ex : extremeOn Ω F x) (j : Fin 3) (k : Fin 3)
    (nonzero : (gapUnit (gapFlatSpace Ω (F j) x)).val k ≠ 0) :
    ∀ᶠ z in 𝓝 x, extremeOn Ω F z → (gapUnit (gapFlatSpace Ω (F j) z)).val k ≠ 0 := by
  let T := gapFlatSpace Ω (F j) x
  let v := gapUnit T
  have rk : finrank ℝ T=1 := (S.flat_chord hx ex j).1
  have vn : v.val ≠ 0 := fun e => by simpa [e] using mem_sphere_zero_iff_norm.mp v.property
  have span : ℝ ∙ v.val=T := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr (gapUnit_mem rk)) (by rw [rk,finrank_span_singleton vn])
  let O := {u : Sphere 3 | u.val k ≠ 0}
  have op : IsOpen O := isOpen_ne_fun ((PiLp.continuous_apply 2 _ k).comp continuous_subtype_val) continuous_const
  have near := S.direction_continuity hx ex j op (fun u hu => by
    change u.val ∈ T at hu
    obtain ⟨t,eq⟩ := Submodule.mem_span_singleton.mp (span.symm ▸ hu)
    have tn : t≠0 := by
      rintro rfl
      have zero : u.val=0 := by simpa using eq.symm
      simpa [zero] using mem_sphere_zero_iff_norm.mp u.property
    change u.val k≠0
    rw [← eq,PiLp.smul_apply,smul_eq_mul]
    exact mul_ne_zero tn nonzero)
  filter_upwards [near,isOpen_ball.mem_nhds hx] with z hz hb ext
  exact hz ext _ (gapUnit_mem (S.flat_chord hb ext j).1)

end AFEquality.Parabolic
