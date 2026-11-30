/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PhysicalWallBoundary
import AFEquality.MixedWallAffinity
import AFEquality.RuledDoubleWall
import AFEquality.RuledEnvelopeChart
import AFEquality.CompactSlopeCut

/-! The branch in which both wall entries are the double-ruling entries.
Every input below comes from the centered envelope and the box witness. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter MeasureTheory Extrusion Extrusion.WallLeaf Extrusion.WallCut Extrusion.MixedChartWindow
open scoped Topology RealInnerProductSpace

theorem CenteredEnvelope.exclude_double_wall {Ω P : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ}
    {R b : ℝ} (env : CenteredEnvelope Ω P F R b) (op : IsOpen Ω)
    (inside : closedBall (0 : Space 3) R ⊆ Ω) :
    let f (j : Fin 3) := ballEnvelope 0 b (F j)
    ∀ r, 0<r → r≤b/1048576 → ∀ x ∈ parabolicBox r, ∀ (N : Space 3 →L[ℝ] ℝ), N≠0 →
      let I : Finset (Fin 3) := {0}ᶜ
      let A := flatDirectionsOn Ω (∑ j ∈ I, f j) x
      N.toLinearMap.ker=Submodule.span ℝ A → Module.finrank ℝ (Submodule.span ℝ A)=2 →
      (∀ d ∈ A, d ∈ flatDirectionsOn Ω (f 0) x → d=0) →
      (∀ j : Fin 2, ∃ p : Space 3 →L[ℝ] ℝ, ∃ h : ℝ, 0<h ∧
        subgradOn Ω (f ((0:Fin 3).succAbove j)) x = (fun t : ℝ => p+t • N) '' Icc 0 h) → False := by
  classical
  intro f r hr tiny x box N nz I A ker rank no fibers
  choose p h pos fiber using fibers
  obtain ⟨n,a,unit,ap,rep⟩ := normalize_wall_normal N nz
  let u : Sphere 3 := ⟨n,mem_sphere_zero_iff_norm.mpr unit⟩
  have normN : N=a • innerSL ℝ u.val := rep
  subst N
  let N := a • innerSL ℝ u.val
  have bp := env.positive
  have br : b≤R := by linarith [env.clearance]
  have xb : x ∈ ball (0 : Space 3) b := mem_ball_zero_iff.mpr
    ((norm_from_box box (by linarith [env.radius_le])).trans_lt (by linarith))
  have cv (j) : ConvexOn ℝ Ω (f j) := env.replacement.convex j
  have room := (closedBall_subset_closedBall (x:=(0 : Space 3)) br).trans inside
  let W := wallBallWindow op (cv 0).1 bp room
  let B (j : Fin 3) : W.Entry := ⟨f j,cv j⟩
  let g (j : Fin 2) := B ((0 : Fin 3).succAbove j)
  let C (j : Fin 2) := contactSet Ω (g j).val (wallMiddleSlope (p j) N (h j))
  let S (j : Fin 2) := closedBall (0 : Space 3) b ∩ C j
  have data := box_wall_clipped_contacts op f cv 0 N xb room ker p h pos fiber
    (fun j => env.replacement.boundary _)
  have region : ball (0 : Space 3) b ⊆ interior W.region :=
    interior_maximal ball_subset_closedBall isOpen_ball
  let T : Fin 3 → W.Entry := Fin.cons (g 0) (Fin.cons (g 1) (fun _ => B 0))
  have zero : W.mass 0 T (ball 0 b)=0 := by
    rw [← measureReal_eq_zero_iff (measure_ne_top _ _),W.mass_open 0 T isOpen_ball,inter_eq_left.mpr region]
    let σ : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 0 2)
    have order : (fun j => (T j).val)=f ∘ σ := by funext j; fin_cases j <;> rfl
    rw [order,mixedMass_permute]
    exact env.replacement.null _ (ball_subset_ball br) isOpen_ball
  have flip : W.mass 0 (Fin.cons (g 1) (Fin.cons (g 0) (fun _ => B 0))) (ball 0 b)=0 := by
    rw [← mass_swap W 0 (g 0) (g 1) (fun _ => B 0)]; exact zero
  have flux (j k : Fin 2) (null : W.mass 0 (Fin.cons (g j) (Fin.cons (g k) (fun _ => B 0))) (ball 0 b)=0) :=
    W.compact_slope_cut_divergence 0 (Fin.cons (g k) (fun _ => B 0)) (g j) isOpen_ball region null
      ({wallMiddleSlope (p j) N (h j)} : Set _) isCompact_singleton
  have edge := physical_wall_boundary W g (B 0) x u p ap bp h pos region room xb
    (fun j => env.replacement.boundary _) fiber data.2.1 data.2.2.2 (flux 0 1 zero) (flux 1 0 flip)
  have confined : S 0 ∩ S 1 ⊆ ball 0 b := env.replacement.ruled.double_contacts_close op cv bp
    env.radius_le room (fun y hy => env.adapted y (ball_subset_closedBall hy)) env.replacement.boundary
    hr tiny box N ker rank p h pos fiber edge
  have full : C 0 ∩ C 1=S 0 ∩ S 1 := full_wall_of_confined_clips
    (convex_contactSet (g 0).property _) (convex_contactSet (g 1).property _)
    ⟨data.2.2.1.1.2,data.2.2.1.2.2⟩ xb confined
  have compact : IsCompact (C 0 ∩ C 1) := full ▸ (data.1 0).2.1.inter (data.1 1).2.1
  have near : ∀ᶠ w : N.toLinearMap.ker in 𝓝 0, x+(w : Space 3) ∈ C 0 ∩ C 1 :=
    data.2.2.2.mono fun _ hy => ⟨hy.1.2,hy.2.2⟩
  obtain ⟨intL,l,c,aff⟩ := affine_confined_kinks W g (B 0) x u p ap bp h pos region room xb
    (fun j => env.replacement.boundary _) fiber compact (full ▸ confined) near (flux 0 1 zero) (flux 1 0 flip)
  let e := wallPointFrame x u
  let L := (fun z => e (plane z)) ⁻¹' (C 0 ∩ C 1)
  have at0 : e 0+wallTangent e 0=x := by simp [e]
  have sumcv (K : Finset (Fin 3)) : ConvexOn ℝ Ω (∑ j ∈ K, f j) := by
    induction K using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact convexOn_const (0:ℝ) (cv 0).1
    | insert j K hj ih => rw [Finset.sum_insert hj]; exact (cv j).add ih
  refine exclude_affine_wall (g:=∑ j ∈ I, f j) (f:=f 0) op (K:=L) intL (e 0) (wallTangent e)
    (e.linearIsometryEquiv.injective.comp plane_embedding.injective) ?_ (sumcv I) ?_ ?_ l c ?_
  · intro y hy; rw [plane_as_tangent]; exact (show e (plane y) ∈ C 0 ∩ C 1 from hy).1.1
  · rw [at0,range_wallPointFrame x u ap]; exact ker.le
  · rwa [at0]
  · intro y hy; rw [plane_as_tangent]; exact aff y hy

end AFEquality.Parabolic
