/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MixedWallAffinity
import AFEquality.WallBallWindow
import AFEquality.CompactSlopeCut
import AFEquality.RuledEnvelopeChart

/-! The mixed branch of the box-wall exclusion. Its two independent
divergence identities follow from the null mass of the centered envelope. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter MeasureTheory Extrusion Extrusion.WallLeaf Extrusion.WallCut Extrusion.MixedChartWindow
open scoped Topology RealInnerProductSpace

private theorem mixed_pair_null (W : MixedChartWindow 3) (F : Fin 3 → W.Entry)
    {D : Set (Space 3)} (od : IsOpen D) (inside : D ⊆ interior W.region)
    (nullity : mixedMongeAmpereMass W.domain D (fun j => (F j).val)=0)
    (o : Fin 3) (odd : o≠0) :
    W.mass 0 (Fin.cons (F (o.succAbove 0)) (Fin.cons (F (o.succAbove 1)) (fun _ => F o))) D=0 := by
  let T : Fin 3 → W.Entry := Fin.cons (F (o.succAbove 0)) (Fin.cons (F (o.succAbove 1)) (fun _ => F o))
  change W.mass 0 T D=0
  rw [← measureReal_eq_zero_iff (measure_ne_top _ _),W.mass_open 0 T od,inter_eq_left.mpr inside]
  fin_cases o
  · exact (odd rfl).elim
  · have order : (fun j => (T j).val)=(fun j => (F j).val) ∘ Equiv.swap 1 2 := by
      funext j; fin_cases j <;> rfl
    rw [order,mixedMass_permute]; exact nullity
  · have order : (fun j => (T j).val)=(fun j => (F j).val) := by funext j; fin_cases j <;> rfl
    rw [order]; exact nullity

set_option maxHeartbeats 1600000 in
/-- No mixed wall of a box witness can attain a value in a sufficiently
small parabolic box, for either choice of the omitted double entry. -/
theorem CenteredEnvelope.exclude_mixed_wall {Ω P : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ}
    {R b : ℝ} (env : CenteredEnvelope Ω P F R b) (op : IsOpen Ω)
    (inside : closedBall (0 : Space 3) R ⊆ Ω) :
    let f (j : Fin 3) := ballEnvelope 0 b (F j)
    ∃ δ > (0:ℝ), ∀ r, 0<r → r≤δ → ∀ x ∈ parabolicBox r, ∀ (o : Fin 3), o≠0 →
      ∀ (N : Space 3 →L[ℝ] ℝ), N≠0 →
      let I : Finset (Fin 3) := {o}ᶜ
      let A := flatDirectionsOn Ω (∑ j ∈ I, f j) x
      N.toLinearMap.ker=Submodule.span ℝ A →
      (∀ d ∈ A, d ∈ flatDirectionsOn Ω (f o) x → d=0) →
      (∀ j : Fin 2, ∃ p : Space 3 →L[ℝ] ℝ, ∃ h : ℝ, 0<h ∧
        subgradOn Ω (f (o.succAbove j)) x = (fun t : ℝ => p+t • N) '' Icc 0 h) → False := by
  classical
  intro f
  obtain ⟨δ,dp,close⟩ := env.compact_mixed_pair op inside
  obtain ⟨η,hη,small⟩ := env.crossing
  refine ⟨min δ η,lt_min dp hη,?_⟩
  intro r hr cap x box o odd N nz I A ker excl fibers
  choose p h pos fiber using fibers
  have confined := close r hr (cap.trans (min_le_left ..)) x box o odd N nz p h pos fiber
  obtain ⟨n,a,unit,ap,rep⟩ := normalize_wall_normal N nz
  let v : Sphere 3 := ⟨n,mem_sphere_zero_iff_norm.mpr unit⟩
  have normN : N=a • innerSL ℝ v.val := rep
  subst N
  let N := a • innerSL ℝ v.val
  have xb := (small r hr (cap.trans (min_le_right ..))).1 box
  have bp := env.positive
  have cv (j) : ConvexOn ℝ Ω (f j) := env.replacement.convex j
  have br : b≤R := by linarith [env.clearance]
  have room := (closedBall_subset_closedBall (x:=(0 : Space 3)) br).trans inside
  let W := wallBallWindow op (cv 0).1 bp room
  let B (j : Fin 3) : W.Entry := ⟨f j,cv j⟩
  let g (j : Fin 2) := B (o.succAbove j)
  let C (j : Fin 2) := contactSet Ω (g j).val (wallMiddleSlope (p j) N (h j))
  change IsCompact (C 0 ∩ C 1) ∧ C 0 ∩ C 1 ⊆ ball 0 b at confined
  have geom := box_wall_clipped_contacts op f cv o N xb room ker p h pos fiber
    (fun j => env.replacement.boundary _)
  have near : ∀ᶠ w : N.toLinearMap.ker in 𝓝 0, x+(w : Space 3) ∈ C 0 ∩ C 1 :=
    geom.2.2.2.mono fun _ hy => ⟨hy.1.2,hy.2.2⟩
  have region : ball (0 : Space 3) b ⊆ interior W.region := by
    change ball _ b ⊆ interior (closedBall _ b); rw [interior_closedBall _ bp.ne']
  have zero := mixed_pair_null W B isOpen_ball region
    (env.replacement.null _ (ball_subset_ball br) isOpen_ball) o odd
  have flip : (W.mass 0 (Fin.cons (g 1) (Fin.cons (g 0) (fun _ => B o)))) (ball 0 b)=0 := by
    rw [mass_swap]; exact zero
  have flux (j k : Fin 2) (null : W.mass 0 (Fin.cons (g j) (Fin.cons (g k) (fun _ => B o))) (ball 0 b)=0) :=
    W.compact_slope_cut_divergence 0 (Fin.cons (g k) (fun _ => B o)) (g j) isOpen_ball region null
      ({wallMiddleSlope (p j) N (h j)} : Set _) isCompact_singleton
  obtain ⟨intL,l,c,aff⟩ := affine_confined_kinks W g (B o) x v p ap bp h pos region room xb
    (fun j => env.replacement.boundary _) fiber confined.1 confined.2 near (flux 0 1 zero) (flux 1 0 flip)
  let e := wallPointFrame x v
  let L := (fun z => e (plane z)) ⁻¹' (C 0 ∩ C 1)
  have at0 : e 0+wallTangent e 0=x := by simp [e]
  have sumcv (K : Finset (Fin 3)) : ConvexOn ℝ Ω (∑ j ∈ K, f j) := by
    induction K using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact convexOn_const (0:ℝ) (cv 0).1
    | insert j K hj ih => rw [Finset.sum_insert hj]; exact (cv j).add ih
  refine exclude_affine_wall (g:=∑ j ∈ I, f j) (f:=f o) op (K:=L) intL (e 0) (wallTangent e)
    (e.linearIsometryEquiv.injective.comp plane_embedding.injective) ?_ (sumcv I) ?_ ?_ l c ?_
  · intro y hy
    rw [plane_as_tangent]
    exact (show e (plane y) ∈ C 0 ∩ C 1 from hy).1.1
  · rw [at0,range_wallPointFrame x v ap]; exact ker.le
  · rwa [at0]
  · intro y hy; rw [plane_as_tangent]; exact aff y hy

end AFEquality.Parabolic
