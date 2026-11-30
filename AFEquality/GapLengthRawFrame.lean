/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawWindow
import AFEquality.GapLengthRulings

/-! Applying the null-ball incidence theorems in a Euclidean page
frame, and choosing global chart representatives for the unrestricted
midpoint tests of the gap-length theorem. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module Extrusion RuledQuadric

theorem GapNullBall.in_frame {Ω F a R} (S : GapNullBall Ω F a R)
    (e : Space 3 ≃ᵃⁱ[ℝ] Space 3) :
    GapNullBall (e ⁻¹' Ω) (fun j => F j ∘ e) (e.symm a) R ∧
      ∀ z ∈ e ⁻¹' Ω, extremeOn (e ⁻¹' Ω) (fun j => F j ∘ e) z ↔ extremeOn Ω F (e z) := by
  let M := affineHomogeneous e.toAffineEquiv
  have chartAt (z : Space 3) : chart M z=e z := by simp [M,chart,weight]
  have positive (z : Space 3) : z ∈ domain M := by simp [domain,weight,M]
  have heights (j : Fin 3) : perspective M (F j)=F j ∘ e := by
    funext z; simp [perspective,chartAt,weight,M]
  have op := S.open_domain.preimage e.continuous
  have cv : Convex ℝ (e ⁻¹' Ω) := (S.convex 0).1.affine_preimage e.toAffineEquiv.toAffineMap
  have into : MapsTo (chart M) (e ⁻¹' Ω) Ω := fun z hz => (chartAt z).symm ▸ hz
  have mapsDist (z : Space 3) : dist (e z) a=dist z (e.symm a) := by simpa using e.dist_map z (e.symm a)
  have inc : closedBall (e.symm a) R ⊆ e ⁻¹' Ω := fun z hz => S.contains (mem_closedBall.mpr
    ((mapsDist z).symm ▸ mem_closedBall.mp hz))
  have mass := perspective_null M S.open_domain op isOpen_ball isOpen_ball cv
    ((isCompact_closedBall a R).of_isClosed_subset isClosed_closure (closure_minimal ball_subset_closedBall isClosed_closedBall))
    ((closure_minimal ball_subset_closedBall isClosed_closedBall).trans S.contains) ⟨a,mem_ball_self S.positive⟩
    (ball_subset_closedBall.trans inc) (fun z _ => positive z) into
    (fun z hz => show dist (chart M z) a<R from by rw [chartAt,mapsDist]; exact hz) F S.convex S.nullity
  simp only [heights] at mass
  refine ⟨⟨S.positive,op,inc,fun j => (S.convex j).comp_affineMap e.toAffineEquiv.toAffineMap,mass⟩,?_⟩
  intro z hz
  simpa only [heights,chartAt] using extreme_perspective_iff M op S.open_domain cv (S.convex 0).1
    (fun z _ => positive z) into hz F S.convex

/-- A single globally convex tuple realizes the original functions on the
whole closed ball and gives exactly the original extreme set in its interior. -/
theorem GapNullBall.global_entries {Ω F a R} (S : GapNullBall Ω F a R) :
    ∃ G : Fin 3 → Space 3 → ℝ, (∀ j, ConvexOn ℝ univ (G j)) ∧
      (∀ j, EqOn (G j) (F j) (closedBall a R)) ∧
      (∀ x ∈ ball a R, x ∈ functionExtremePoints G ↔ extremeOn Ω F x) := by
  let i : Fin 4 := 0
  obtain ⟨B⟩ := S.centered_chart i a S.positive (by simp)
  let H (j : Fin 3) := chartFunction i (B.bodies j)
  let G (j : Fin 3) (x : Space 3) := H j (-a+x)
  let e := AffineEquiv.constVAdd ℝ (Space 3) (-a)
  have h (j : Fin 3) : ConvexOn ℝ univ (G j) := by
    simpa [G,H,e,Function.comp_def] using (convexOn_chartFunction i (B.bodies j)).comp_affineMap e.toAffineMap
  have normDist (x : Space 3) : ‖-a+x‖=dist x a := by rw [dist_eq_norm]; congr 1; abel
  refine ⟨G,h,?_,?_⟩
  · intro j x hx
    simpa [G,H] using B.agrees j (-a+x) (mem_closedBall_zero_iff.mpr ((normDist x).symm ▸ mem_closedBall.mp hx))
  · intro x hx
    have pull := functionExtremePoints_in_ruling_frame H (-a) (LinearIsometryEquiv.refl ℝ (Space 3)) x
    change x ∈ functionExtremePoints G ↔ -a+x ∈ functionExtremePoints H at pull
    rw [pull,← gnomonic_extreme_iff i B.bodies, B.extremes _ (mem_ball_zero_iff.mpr ((normDist x).symm ▸ mem_ball.mp hx))]
    simp

end AFEquality.Parabolic
