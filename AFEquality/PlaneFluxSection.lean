/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PlaneFluxHinge
import AFEquality.PlaneFluxFrame
import AFEquality.RuledEnvelopeChart

/-! The planar flux theorem in an arbitrary affine plane. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module MeasureTheory Extrusion Extrusion.WallLeaf RuledQuadric
open scoped Topology

def planeFluxChart (e : Space 3 ≃ᵃⁱ[ℝ] Space 3) : Space 2 →ᵃ[ℝ] Space 3 :=
  e.toAffineEquiv.toAffineMap.comp plane.toAffineMap

abbrev planeFluxPartners (F : Fin 3 → Space 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (j : Fin 2) :=
  F (![σ 0,σ 2] j)

/-- The mixed measure of the restrictions of the two original partners,
on the original domain pulled back to the plane, vanishes on the whole
disc where the cut entry has only tangential flat directions. -/
theorem GapNullBall.plane_section_zero {Ω F a R} (S : GapNullBall Ω F a R)
    (σ : Equiv.Perm (Fin 3)) (e : Space 3 ≃ᵃⁱ[ℝ] Space 3) {r : ℝ} (rp : 0<r)
    (fits : e '' ball 0 r ⊆ ball a R)
    (tangent : ∀ z ∈ ball (0:Space 3) r, z 0=0 → ∀ d : Space 3,
      e.linearIsometryEquiv d ∈ flatDirectionsOn Ω (F (σ 1)) (e z) → d 0=0) :
    mixedMongeAmpereMass (planeFluxChart e ⁻¹' Ω) (ball (0:Space 2) r)
      (fun j => planeFluxPartners F σ j ∘ planeFluxChart e) = 0 := by
  let W : MixedChartWindow 3 := ⟨Ω,S.open_domain,(S.convex 0).1,closedBall a R,isCompact_closedBall ..,
    ⟨a,mem_closedBall_self S.positive.le⟩,S.contains⟩
  let T (j : Fin 3) : W.Entry := ⟨F j,S.convex j⟩
  let cut := T (σ 1)
  let B (j : Fin 2) := T (![σ 0,σ 2] j)
  let C : Fin 3 → W.Entry := Fin.cons cut B
  have reg : ball a R ⊆ interior W.region := interior_maximal ball_subset_closedBall isOpen_ball
  have null : W.mass 0 C (ball a R)=0 := by
    rw [← measureReal_eq_zero_iff (measure_ne_top _ _),W.mass_open 0 C isOpen_ball,inter_eq_left.mpr reg]
    let τ := (Equiv.swap (0:Fin 3) 1).trans σ
    have eq : (fun j => (C j).val)=F ∘ τ := by funext j; fin_cases j <;> rfl
    rw [eq,mixedMass_permute]
    exact S.nullity
  let A := frameWindow W e
  let f := frameEntry W e cut
  let b (j : Fin 2) := frameEntry W e (B j)
  let D := e ⁻¹' ball a R
  let U := ball (0:Space 3) r
  have sub : U ⊆ D := image_subset_iff.mp fits
  have rd : D ⊆ interior A.region := interior_maximal
    (fun z hz => show e z ∈ W.region from interior_subset (reg hz)) (isOpen_ball.preimage e.continuous)
  have frame := mass_frame W e 0 0 C (Fin.cons f b) (fun _ => 0) (fun _ => 0) (by
    intro j z hz
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [C,cut,f,b,frameEntry])
  have zero : A.mass 0 (Fin.cons f b) D=0 := by
    rwa [frame,Measure.map_apply e.continuous.measurable isOpen_ball.measurableSet] at null
  have hit : (plane ⁻¹' A.region).Nonempty := ⟨0,show plane 0 ∈ A.region from
    interior_subset (rd (sub (by simpa [U] using mem_ball_self (x:=(0:Space 3)) rp)))⟩
  have slope (z : Space 3) (zu : z ∈ U) (level : z 0=0) (d : Space 3)
      (dir : d ∈ flatDirectionsOn A.domain f.val z) : d 0=0 :=
    tangent z zu level d ((plane_flux_flat_pull Ω (F (σ 1)) e.toAffineEquiv.toAffineMap z d).mp dir)
  have planar := PlaneFlux.section_mass_zero A b f (isOpen_ball.preimage e.continuous) rd zero
    isOpen_ball isBounded_ball (convex_ball ..) sub slope hit
  let V := sectionWindow A hit
  let G (j : Fin 2) := sectionEntry A hit (b j)
  have disc : plane ⁻¹' U = ball (0:Space 2) r := by
    ext y
    change plane y ∈ ball 0 r ↔ y ∈ ball 0 r
    simp only [mem_ball_zero_iff,plane,norm_insertZero]
  have reg' : plane ⁻¹' U ⊆ interior V.region := interior_maximal
    (fun y hy => show plane y ∈ A.region from interior_subset (rd (sub hy))) (isOpen_ball.preimage plane_embedding.continuous)
  have real := (measureReal_eq_zero_iff (measure_ne_top (V.mass 0 G) (plane ⁻¹' U))).mpr planar
  rw [V.mass_open 0 G (isOpen_ball.preimage plane_embedding.continuous),inter_eq_left.mpr reg',disc] at real
  exact real

end AFEquality.Parabolic
