/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MinimalContactFace
import AFEquality.ChartFlats

/-! Local persistence of the direction space on its relative interior and
the separation of supporting normals across a hyperplane. -/

noncomputable section
namespace AFEquality
open Set Filter Metric
open scoped Topology RealInnerProductSpace

theorem flatDirections_relative_patch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Set E} (ho : IsOpen Ω) {φ : E → ℝ}
    (hf : ConvexOn ℝ Ω φ) {x : E} (hx : x ∈ Ω) (H : Submodule ℝ E)
    (flat : flatDirectionsOn Ω φ x = (H : Set E)) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball x r, y-x ∈ H → flatDirectionsOn Ω φ y ⊆ H := by
  obtain ⟨p,hp⟩ := subgradOn_nonempty ho hf hx
  let C := Parabolic.contactSet Ω φ p
  have cv : Convex ℝ C := Parabolic.convex_contactSet hf p
  have mem : x ∈ C := ⟨hx,hp⟩
  have eq : lineGerms C cv x mem = H := SetLike.coe_injective
    ((flatDirectionsOn_eq_lineGerms hf hx hp).symm.trans flat)
  obtain ⟨r,hr,inc⟩ := Metric.mem_nhds_iff.mp (Separator.relative_patch_of_lineGerms cv mem H eq.ge)
  refine ⟨r,hr,?_⟩
  intro y hy hd
  let v : H := ⟨y-x,hd⟩
  have inside : v ∈ ball 0 r := mem_ball_zero_iff.mpr (by
    change ‖y-x‖ < r
    exact mem_ball_iff_norm.mp hy)
  have cy : y ∈ C := by
    have near := inc inside
    change x+(y-x) ∈ C at near
    rwa [show x+(y-x)=y by abel] at near
  have inFace : y ∈ Parabolic.flatFace C cv x mem := ⟨cy,eq.symm ▸ hd⟩
  rw [flatDirectionsOn_eq_lineGerms hf cy.1 cy.2,← eq]
  exact Parabolic.lineGerms_le_of_mem_flatFace cv mem inFace

theorem convexOn_normal_support {n : ℕ} (K : Body n) : ConvexOn ℝ univ (h K) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb _
  obtain ⟨z,hz⟩ := exposedFace_nonempty K (a • x+b • y)
  rw [← hz.2,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_support K (innerSL ℝ x) hz.1) ha)
    (mul_le_mul_of_nonneg_left (le_support K (innerSL ℝ y) hz.1) hb)

/-- In the hyperplane of flats through a normal, nearby normals have
all their flat directions in that same hyperplane. -/
theorem touchingSpan_relative_patch {n : ℕ} (K : Body n) (u : Space n) :
    let H := Submodule.span ℝ (touchingCone K u)
    ∃ r : ℝ, 0 < r ∧ ∀ v ∈ ball u r, v-u ∈ H →
      Submodule.span ℝ (touchingCone K v) ≤ H := by
  intro H
  have flat (x : Space n) := (flatDirectionsOn_univ (h K) x).trans (symmetricFlatDirections_support K x)
  obtain ⟨r,hr,inc⟩ := flatDirections_relative_patch isOpen_univ (convexOn_normal_support K)
    (mem_univ u) H (flat u)
  refine ⟨r,hr,fun y hy hd => ?_⟩
  have sub := inc y hy hd
  rw [flat] at sub
  exact sub

/-- A shared support point at two normals supplies a two-sided direction
at each strict convex combination of the normals. -/
theorem normal_chord_flat {n : ℕ} (K : Body n) {k y z : Space n}
    (hy : k ∈ exposedFace K y) (hz : k ∈ exposedFace K z)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (sum : a+b=1) :
    y-z ∈ Submodule.span ℝ (touchingCone K (a • y+b • z)) := by
  rw [← SetLike.mem_coe,← symmetricFlatDirections_support]
  let t := min a b
  have ht : 0 < t := lt_min ha hb
  have active (s r : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ r) (one : s+r=1) :
      h K (s • y+r • z) = s*h K y+r*h K z := by
    apply le_antisymm ((convexOn_normal_support K).2 (mem_univ y) (mem_univ z) hs hr one)
    have l : ⟪s • y+r • z,k⟫ ≤ h K (s • y+r • z) := le_support K (innerSL ℝ _) hy.1
    rwa [inner_add_left,real_inner_smul_left,real_inner_smul_left,hy.2,hz.2] at l
  have e₁ : a • y+b • z+t • (y-z) = (a+t) • y+(b-t) • z := by module
  have e₂ : a • y+b • z-t • (y-z) = (a-t) • y+(b+t) • z := by module
  refine ⟨t,ht,?_⟩
  rw [e₁,e₂,active _ _ (add_nonneg ha.le ht.le) (sub_nonneg.mpr (min_le_right ..)) (by linarith),
    active _ _ (sub_nonneg.mpr (min_le_left ..)) (add_nonneg hb.le ht.le) (by linarith),
    active _ _ ha.le hb.le sum]
  ring

end AFEquality
