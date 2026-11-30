/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RelativeBoundaryHull
import AFEquality.RuledQuadricNullChart
import AFEquality.RuledQuadricNormalForm

/-! Partner contact generation on a sphere about an arbitrary chart point.
Translation of a gnomonic chart transforms the body in the quadratic
slot, so its comparison support is identified using the known two-partner
support identity in dimension four. -/

noncomputable section
namespace AFEquality.Extrusion
open Set Metric MeasureTheory Parabolic RuledQuadric

theorem chart_pair_comparison_support (i : Fin 4) (C : Fin 2 → Body 4) :
    gnomonic i ⁻¹' (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support =
      closure (functionExtremePoints (fun j => chartFunction i (C j))) := by
  obtain ⟨μ,rep,eq⟩ := ball_support_four C
  rw [(mixedAreaMeasure_represents _).unique rep,eq,extremeDirections_cons_ball C (le_refl _),
    (isOpenMap_gnomonic i).preimage_closure_eq_closure_preimage (continuous_gnomonic i)]
  exact congrArg closure (Set.ext (gnomonic_extreme_iff i C))

theorem mixed_contact_hull_on_chart_sphere (i : Fin 4) (K : Body 4) (C : Fin 2 → Body 4)
    (a : Space 3) {r : ℝ} (x : Space 3) (inside : x ∈ ball a r)
    (zero : (mixedAreaMeasure (Fin.cons K C)).toMeasure (gnomonic i '' ball a r)=0)
    (mem : gnomonic i x ∈ (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support)
    {p : Space 3 →L[ℝ] ℝ} (hp : p ∈ subgradOn univ (chartFunction i K) x) :
    x ∈ convexHull ℝ ((sphere a r ∩ gnomonic i ⁻¹' (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support) ∩
      contactSet univ (chartFunction i K) p) := by
  let A := AffineEquiv.constVAdd ℝ (Space 3) a
  let e := Homeomorph.addLeft a
  let M := affineHomogeneous A
  let B (L : Body 4) := dualBody (normalMap i M) L
  have coords (z : Space 3) : chart M z=a+z ∧ weight M z=1 := by simp [M,A,chart,weight]
  have pos (z : Space 3) : z ∈ domain M := by change 0 < weight M z; rw [(coords z).2]; norm_num
  have h (L : Body 4) (z : Space 3) : chartFunction i (B L) z=chartFunction i L (a+z) := by
    rw [show chartFunction i (B L) z=_ from chartFunction_dualBody i M L (pos z),perspective,(coords z).1,(coords z).2,one_mul]
  let Q (D : Fin 2 → Body 4) := gnomonic i ⁻¹' (mixedAreaMeasure (Fin.cons (ballBody _) D)).toMeasure.support
  have transport : Q (B ∘ C)=e ⁻¹' Q C := by
    simp only [Q,chart_pair_comparison_support, e.preimage_closure]
    congr 1
    ext z
    have fsum (I : Finset (Fin 2)) (y) :
        (∑ j ∈ I, chartFunction i ((B ∘ C) j)) y=(∑ j ∈ I, chartFunction i (C j)) (a+y) := by simp [Finset.sum_apply,h]
    have dirs (I : Finset (Fin 2)) :
        symmetricFlatDirections (∑ j ∈ I, chartFunction i ((B ∘ C) j)) z =
        symmetricFlatDirections (∑ j ∈ I, chartFunction i (C j)) (a+z) := by
      ext d; simp only [symmetricFlatDirections,mem_setOf_eq,fsum,add_assoc,add_sub_assoc]
    change (∀ I : Finset (Fin 2), I.Nonempty → _ ≤ _) ↔ (∀ I : Finset (Fin 2), I.Nonempty → _ ≤ _)
    constructor
    · intro g I hi
      have bound := g I hi
      rw [dirs I] at bound
      exact bound
    · intro g I hi
      rw [dirs I]
      exact g I hi
  let y := x-a
  have atX : a+y=x := by dsimp [y]; abel
  have shiftDist (z : Space 3) : dist (a+z) a=‖z‖ := by simp [dist_eq_norm]
  have zero' := chart_bodies_null i M (Fin.cons K C) isOpen_ball isOpen_ball (fun y _ => pos y)
    (fun z (hz : z ∈ ball (0 : Space 3) r) => (coords z).1.symm ▸ (show a+z ∈ ball a r by
      rw [mem_ball,shiftDist]; exact mem_ball_zero_iff.mp hz)) ((mixed_chart_null_iff i _ isOpen_ball).mpr zero)
  have tuple : (fun j : Fin 3 => chartFunction i (dualBody (normalMap i M) ((Fin.cons K C : Fin 3 → Body 4) j))) =
      (fun j : Fin 3 => chartFunction i ((Fin.cons (B K) (B ∘ C) : Fin 3 → Body 4) j)) := by
    funext j; exact Fin.cases rfl (fun _ => rfl) j
  rw [tuple] at zero'
  have yIn : y ∈ ball (0 : Space 3) r := mem_ball_zero_iff.mpr (show dist x a < r from inside)
  have zSupp (z) : z ∈ Q (B ∘ C) ↔ a+z ∈ Q C := by rw [transport]; rfl
  have grad (z : Space 3) : p ∈ subgradOn univ (chartFunction i (B K)) z ↔ p ∈ subgradOn univ (chartFunction i K) (a+z) := by
    constructor
    · intro g w _
      have l := g (w-a) (mem_univ _)
      rw [h,h,show a+(w-a)=w by abel,show w-a-z=w-(a+z) by abel] at l
      exact l
    · intro g w _
      have l := g (a+w) (mem_univ _)
      rw [h,h]
      rwa [add_sub_add_left_eq_sub] at l
  have convex := mixed_contact_hull_on_sphere i (B K) (B ∘ C) yIn ((mixed_chart_null_iff i _ isOpen_ball).mp zero')
    ((zSupp y).mpr (atX.symm ▸ mem)) ((grad y).mpr (atX.symm ▸ hp))
  have push := mem_image_of_mem A.toAffineMap convex
  rw [A.toAffineMap.image_convexHull] at push
  change a+y ∈ convexHull ℝ _ at push
  rw [atX] at push
  refine convexHull_mono ?_ push
  rintro _ ⟨z,⟨⟨sphere,compare⟩,slope⟩,rfl⟩
  refine ⟨⟨?_,(zSupp z).mp compare⟩,mem_univ _,(grad z).mp slope.2⟩
  change dist (a+z) a=r
  rw [shiftDist,mem_sphere_zero_iff_norm.mp sphere]

end AFEquality.Extrusion
