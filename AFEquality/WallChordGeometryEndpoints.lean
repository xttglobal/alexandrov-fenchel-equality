/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallChordGeometry

/-! Circle endpoints, common lines, and exclusion of corners from open wall
segments. These forms are useful when passing from pointwise cuts to edges. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter
open scoped Topology RealInnerProductSpace

/-- The whole open line section is the open segment between two distinct
circle contacts. Its closed endpoints belong to the original flat. -/
theorem LocalChord.endpoints {S : Set (Space 2)} {y n : Space 2} (ch : LocalChord S y n) :
    ∃ u ∈ S ∩ sphere 0 1, ∃ v ∈ S ∩ sphere 0 1, u ≠ v ∧
      {z : Space 2 | ⟪n,z⟫ = ⟪n,y⟫} ∩ ball 0 1 = openSegment ℝ u v := by
  let N := (innerSL ℝ n).toLinearMap
  have nn : ⟪n,n⟫ = 1 := inner_self_eq_one_of_norm_eq_one ch.unit
  have nz : N ≠ 0 := fun eq => zero_ne_one ((show N n = 0 from eq ▸ rfl).symm.trans nn)
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  rw [finrank_euclideanSpace,Fintype.card_fin] at dim
  letI : Nontrivial N.ker := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨w,wu⟩ := exists_norm_eq N.ker (zero_le_one : (0:ℝ) ≤ 1)
  let v : Space 2 := w
  have vn : ‖v‖ = 1 := wu
  have vv : ⟪v,v⟫ = 1 := inner_self_eq_one_of_norm_eq_one vn
  have nv : ⟪n,v⟫ = 0 := LinearMap.mem_ker.mp w.property
  have vn' : ⟪v,n⟫ = 0 := (real_inner_comm n v).trans nv
  have vne : v ≠ 0 := by intro eq; simp [eq] at vn
  have span : ℝ ∙ v = N.ker := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr w.property)
    (by rw [finrank_span_singleton vne]; omega)
  let a := ⟪n,y⟫
  have small : |a| < 1 := (abs_real_inner_le_norm n y).trans_lt (by simpa [ch.unit] using ch.inside)
  let ρ := Real.sqrt (1-a^2)
  have pos : 0 < 1-a^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one a).mpr small)
  have rp : 0 < ρ := Real.sqrt_pos.mpr pos
  have rr : ρ^2 = 1-a^2 := Real.sq_sqrt pos.le
  let l : ℝ →ᵃ[ℝ] Space 2 := AffineMap.lineMap (a • n) (a • n+v)
  have eval (t : ℝ) : l t = a • n+t • v := by
    simp [l,AffineMap.lineMap_apply_module',add_comm]
  have level (t : ℝ) : ⟪n,l t⟫ = a := by
    simp only [eval,inner_add_right,real_inner_smul_right,nn,nv,mul_one,mul_zero,add_zero]
  have coord (t : ℝ) : ⟪v,l t⟫ = t := by
    simp only [eval,inner_add_right,real_inner_smul_right,vn',vv,mul_one,mul_zero,zero_add]
  have normSq (t : ℝ) : ‖l t‖^2 = a^2+t^2 := by
    rw [eval,norm_add_sq_real]
    simp [norm_smul,ch.unit,vn,real_inner_smul_left,real_inner_smul_right,nv]
  have circle {t : ℝ} (ht : t^2 = ρ^2) : l t ∈ S ∩ sphere 0 1 := by
    have eq : ‖l t‖ = 1 := by nlinarith only [norm_nonneg (l t),normSq t,rr,ht]
    exact ⟨ch.section_mem _ eq.le (level t), mem_sphere_zero_iff_norm.mpr eq⟩
  refine ⟨l (-ρ),circle (neg_sq ρ),l ρ,circle rfl,?_,?_⟩
  · intro eq
    have bad := coord (-ρ)
    rw [eq,coord] at bad
    linarith
  · rw [← image_openSegment ℝ l,openSegment_eq_Ioo (show -ρ < ρ by linarith)]
    ext z
    constructor
    · intro hz
      have ker : z-a • n ∈ N.ker := LinearMap.mem_ker.mpr (by
        change ⟪n,z-a • n⟫ = 0
        rw [inner_sub_right,real_inner_smul_right,nn,mul_one,(show ⟪n,z⟫=a from hz.1),sub_self])
      rw [← span,Submodule.mem_span_singleton] at ker
      obtain ⟨t,ht⟩ := ker
      have eq : l t = z := by rw [eval,ht]; abel
      have ns := normSq t
      rw [eq] at ns
      have ts : t^2 < ρ^2 := by
        linarith only [ns,rr,(sq_lt_one_iff₀ (norm_nonneg z)).mpr (mem_ball_zero_iff.mp hz.2)]
      refine ⟨t,abs_lt.mp ((sq_lt_sq₀ (abs_nonneg t) rp.le).mp ?_),eq⟩
      rwa [sq_abs]
    · rintro ⟨t,ht,rfl⟩
      have ts := (sq_lt_sq₀ (abs_nonneg t) rp.le).mpr (abs_lt.mpr ht)
      rw [sq_abs] at ts
      exact ⟨level t,mem_ball_zero_iff.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mp
        (by linarith only [normSq t,ts,rr]))⟩

/-- With no assumption on the interior of their intersection, two chords
through y have parallel unit normals (either orientation), or cross in the
single point y. -/
theorem chords_coincide_or_cross {F G : Set (Space 2)} {y n m : Space 2}
    (f : LocalChord F y n) (g : LocalChord G y m) :
    ((n = m ∨ n = -m) ∧ {z : Space 2 | ⟪n,z⟫ = ⟪n,y⟫} = {z | ⟪m,z⟫ = ⟪m,y⟫}) ∨
      (|⟪n,m⟫| < 1 ∧ {z : Space 2 | ⟪n,z⟫ = ⟪n,y⟫} ∩ {z | ⟪m,z⟫ = ⟪m,y⟫} = {y}) := by
  by_cases eq : n = m
  · exact Or.inl ⟨Or.inl eq,by rw [eq]⟩
  by_cases opp : n = -m
  · exact Or.inl ⟨Or.inr opp,by simp [opp]⟩
  have d := norm_sub_sq_real n m
  have s := norm_add_sq_real n m
  rw [f.unit,g.unit] at d s
  have tr : |⟪n,m⟫| < 1 := abs_lt.mpr
    ⟨by linarith only [s,sq_pos_of_pos (norm_pos_iff.mpr (fun h => opp (eq_neg_of_add_eq_zero_left h)))],
     by linarith only [d,sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr eq))]⟩
  exact Or.inr ⟨tr,Set.ext fun z => ⟨fun hz => corner_lines_meet_once f.unit g.unit tr hz.1 hz.2,
    fun hz => (mem_singleton_iff.mp hz) ▸ ⟨rfl,rfl⟩⟩⟩

/-- A supporting line through the interior of a wall side contains its
endpoints. The low-wall side argument uses this with either flat. -/
theorem endpoint_on_support {a b y v : Space 2} (av : ⟪v,a⟫ ≤ ⟪v,y⟫)
    (bv : ⟪v,b⟫ ≤ ⟪v,y⟫) (onSide : y ∈ openSegment ℝ a b) : ⟪v,a⟫ = ⟪v,y⟫ := by
  obtain ⟨s,t,hs,ht,sum,eq⟩ := onSide
  refine av.eq_of_not_lt fun lt => ?_
  have comb : s*⟪v,a⟫+t*⟪v,b⟫ = ⟪v,y⟫ := by
    rw [← real_inner_smul_right,← real_inner_smul_right,← inner_add_right,eq]
  have h := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left lt hs) (mul_le_mul_of_nonneg_left bv ht.le)
  rw [comb,← add_mul,sum,one_mul] at h
  exact h.false

/-- A transverse corner cannot be in the relative interior of a nondegenerate
wall segment. This form only needs the global supporting inequalities. -/
theorem corner_extreme_of_bounds {F G : Set (Space 2)} {y n m : Space 2}
    (hy : y ∈ F ∩ G) (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (tr : |⟪n,m⟫| < 1)
    (bf : ∀ z ∈ F, ⟪n,z⟫ ≤ ⟪n,y⟫) (bg : ∀ z ∈ G, ⟪m,z⟫ ≤ ⟪m,y⟫) :
    y ∈ (F ∩ G).extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨hy,?_⟩
  intro a ha b hb ab
  exact corner_lines_meet_once hn hm tr (endpoint_on_support (bf _ ha.1) (bf _ hb.1) ab)
    (endpoint_on_support (bg _ ha.2) (bg _ hb.2) ab)

theorem corner_is_extreme {F G : Set (Space 2)} {y n m : Space 2}
    (f : LocalChord F y n) (g : LocalChord G y m) (tr : |⟪n,m⟫| < 1) :
    y ∈ (F ∩ G).extremePoints ℝ :=
  corner_extreme_of_bounds ⟨f.section_mem y f.inside.le rfl,g.section_mem y g.inside.le rfl⟩
    f.unit g.unit tr f.bound g.bound

end AFEquality.Parabolic
