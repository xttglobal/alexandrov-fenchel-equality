/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FixedBoxWitness
import AFEquality.MixedWallContact
import AFEquality.ContactHugging

/-! The plane and the two clipped contacts of a box
witness. The normal and the midpoint slopes are those delivered by
the box alternative. The common contact contains a neighborhood of the
witness in that plane. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter Module
open scoped Topology

private theorem span_of_relative_patch {C : Set (Space 3)} {x : Space 3}
    (V : Submodule ℝ (Space 3)) (incl : C ⊆ AffineSubspace.mk' x V)
    (near : ∀ᶠ w : V in 𝓝 0, x+(w:Space 3) ∈ C) :
    affineSpan ℝ C=AffineSubspace.mk' x V := by
  let A := affineSpan ℝ C
  have hx : x ∈ C := by simpa using near.self_of_nhds
  have xA := subset_affineSpan ℝ C hx
  have dir : V ≤ A.direction := by
    intro d hd
    let v : V := ⟨d,hd⟩
    have c : Continuous (fun t : ℝ => t • v) := by fun_prop
    have tend : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
      simpa using (c.tendsto 0).mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have gt : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht,w⟩ := (gt.and (tend.eventually near)).exists
    have diff := A.vsub_mem_direction (subset_affineSpan ℝ C w) xA
    change x+t • d-x ∈ A.direction at diff
    rw [add_sub_cancel_left] at diff
    simpa only [smul_smul,inv_mul_cancel₀ ht.ne',one_smul] using A.direction.smul_mem t⁻¹ diff
  apply (affineSpan_le.mpr incl).antisymm
  exact (AffineSubspace.mk'_le_mk'_iff x).mpr dir |>.trans_eq (AffineSubspace.mk'_eq xA)

abbrev wallMiddleSlope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p N : E →L[ℝ] ℝ) (h : ℝ) := p+(h/2) • N

def clippedWallContact (Ω : Set (Space 3)) (f : Space 3 → ℝ)
    (p N : Space 3 →L[ℝ] ℝ) (h R : ℝ) :=
  closedBall (0 : Space 3) R ∩ contactSet Ω f (wallMiddleSlope p N h)

theorem box_wall_clipped_contacts {Ω : Set (Space 3)} (op : IsOpen Ω)
    (F : Fin 3 → Space 3 → ℝ) (cv : ∀ j, ConvexOn ℝ Ω (F j))
    (o : Fin 3) (N : Space 3 →L[ℝ] ℝ) {x : Space 3} {R : ℝ}
    (inside : x ∈ ball (0 : Space 3) R) (inc : closedBall (0 : Space 3) R ⊆ Ω)
    (kernel : N.toLinearMap.ker=Submodule.span ℝ (flatDirectionsOn Ω (∑ j ∈ ({o}ᶜ : Finset _), F j) x))
    (p : Fin 2 → Space 3 →L[ℝ] ℝ) (h : Fin 2 → ℝ) (positive : ∀ j, 0 < h j)
    (fiber : ∀ j, subgradOn Ω (F (o.succAbove j)) x = (fun t : ℝ => p j+t • N) '' Icc 0 (h j))
    (env : ∀ j, EqOn (F (o.succAbove j)) (boundaryEnvelope (sphere 0 R) (F (o.succAbove j))) (closedBall 0 R)) :
    let V := N.toLinearMap.ker
    let P := AffineSubspace.mk' x V
    let S (j : Fin 2) := clippedWallContact Ω (F (o.succAbove j)) (p j) N (h j) R
    (∀ j, Convex ℝ (S j) ∧ IsCompact (S j) ∧ affineSpan ℝ (S j)=P ∧
      S j=convexHull ℝ (S j ∩ sphere 0 R)) ∧
    affineSpan ℝ (S 0 ∩ S 1)=P ∧ x ∈ S 0 ∩ S 1 ∧
    ∀ᶠ w : V in 𝓝 0, x+(w : Space 3) ∈ S 0 ∩ S 1 := by
  classical
  intro V P S
  let I : Finset (Fin 3) := {o}ᶜ
  let f (j : Fin 2) := F (o.succAbove j)
  let m (j : Fin 2) := wallMiddleSlope (p j) N (h j)
  let C (j : Fin 2) := contactSet Ω (f j) (m j)
  have xΩ := inc (ball_subset_closedBall inside)
  have half (j) : 0 < h j/2 := by have := positive j; linarith
  have slopeAt (j) (t : ℝ) (ht : t ∈ Icc 0 (h j)) : p j+t • N ∈ subgradOn Ω (f j) x := by
    rw [show subgradOn Ω (f j) x=_ from fiber j]
    exact mem_image_of_mem _ ht
  have atx (j) : x ∈ C j := ⟨xΩ,slopeAt j _ ⟨(half j).le,by linarith only [half j]⟩⟩
  have sum : (∑ i ∈ I,F i) = ∑ j : Fin 2, F (o.succAbove j) := by
    dsimp only [I]
    rw [← Fin.image_succAbove_univ o,Finset.sum_image (fun i _ j _ h => o.succAbove_right_injective h)]
  have convexSum : ConvexOn ℝ Ω (∑ i ∈ I,F i) := by rw [sum,Fin.sum_univ_two]; exact (cv _).add (cv _)
  obtain ⟨q,hq⟩ := subgradOn_nonempty op convexSum xΩ
  have tangent (j : Fin 2) : V ≤ lineGerms (C j) (convex_contactSet (cv _) _) x (atx j) := by
    intro d hd
    have member : d ∈ Submodule.span ℝ (flatDirectionsOn Ω (∑ i ∈ I,F i) x) := kernel ▸ hd
    rw [flatDirectionsOn_eq_lineGerms convexSum xΩ hq,Submodule.span_eq] at member
    have flat : d ∈ flatDirectionsOn Ω (∑ i ∈ I,F i) x := flatDirectionsOn_eq_lineGerms convexSum xΩ hq ▸ member
    have entry := (flatDirectionsOn_sum op (cv 0).1 xΩ F cv I d).mp flat (o.succAbove j) (by simp [I])
    rw [flatDirectionsOn_eq_lineGerms (cv _) xΩ (atx j).2] at entry
    exact entry
  have within (j) : S j ⊆ P := by
    intro y hy
    apply (AffineSubspace.mem_mk').mpr
    apply LinearMap.mem_ker.mpr
    have neg : m j-(h j/2) • N ∈ subgradOn Ω (f j) x := by
      simpa [m,wallMiddleSlope] using slopeAt j 0 ⟨le_rfl,(positive j).le⟩
    have pos : m j+(h j/2) • N ∈ subgradOn Ω (f j) x := by
      have eq : m j+(h j/2) • N=p j+h j • N := by
        rw [show m j=p j+(h j/2) • N from rfl,add_assoc,← add_smul,add_halves]
      exact eq ▸ slopeAt j _ ⟨(positive j).le,le_rfl⟩
    exact kink_contact_kernel (atx j) hy.2 (half j) (half j) neg pos
  have nearBall : ∀ᶠ w : V in 𝓝 0, x+(w:Space 3) ∈ ball 0 R := by
    have c : Continuous (fun w : V => x+(w:Space 3)) := continuous_const.add continuous_subtype_val
    apply (c.tendsto 0).eventually (isOpen_ball.mem_nhds (by simpa using inside))
  have patch (j) : ∀ᶠ w : V in 𝓝 0, x+(w:Space 3) ∈ S j := by
    filter_upwards [nearBall,Separator.relative_patch_of_lineGerms (convex_contactSet (cv _) _) (atx j) V (tangent j)] with w bw cw
    exact ⟨ball_subset_closedBall bw,cw⟩
  have both := (patch 0).and (patch 1)
  have xBoth : x ∈ S 0 ∩ S 1 := ⟨⟨ball_subset_closedBall inside,atx 0⟩,⟨ball_subset_closedBall inside,atx 1⟩⟩
  refine ⟨fun j => ?_,span_of_relative_patch V (inter_subset_left.trans (within 0)) both,xBoth,both⟩
  have co := compact_clipped_contact op (isCompact_closedBall (0 : Space 3) R) inc (cv (o.succAbove j)) (m j)
  have cvS := (convex_closedBall (0 : Space 3) R).inter (convex_contactSet (cv (o.succAbove j)) (m j))
  refine ⟨cvS,co,span_of_relative_patch V (within j) (patch j),Subset.antisymm ?_ (convexHull_min inter_subset_left cvS)⟩
  have hull := convexHull_sphere_eq_closedBall (0 : Space 3) ((norm_nonneg x).trans (mem_ball_zero_iff.mp inside).le)
  have gen := envelope_contact_subset_hull (isCompact_sphere (0 : Space 3) R) (hull.symm ▸ inc)
    (((cv (o.succAbove j)).continuousOn op).mono (sphere_subset_closedBall.trans inc)) (hull.symm ▸ env j) (m j)
  rw [hull] at gen
  apply gen.trans (convexHull_mono ?_)
  exact fun z hz => ⟨⟨sphere_subset_closedBall hz.1,hz.2⟩,hz.1⟩

end AFEquality.Parabolic
