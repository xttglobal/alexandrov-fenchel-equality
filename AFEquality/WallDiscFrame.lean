/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallFullChords
import Mathlib.Geometry.Euclidean.Projection
import Mathlib.Analysis.Convex.Intrinsic

/-! Coordinates on the section of a round three-dimensional ball by
the wall plane. The section becomes the unit disc. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module EuclideanGeometry
open scoped RealInnerProductSpace

structure WallDiscFrame (P : AffineSubspace ℝ (Space 3)) [Nonempty P] (R : ℝ) where
  chart : Space 2 ≃ᵃ[ℝ] P
  radius : ℝ
  large : R/2 < radius
  dist_chart : ∀ x y, dist (chart x) (chart y)=radius*dist x y
  sphere_chart : ∀ x, (chart x : Space 3) ∈ sphere 0 R ↔ ‖x‖=1
  small_chart : ∀ x, ‖(chart x : Space 3)‖ < R/4 → ‖x‖ < 1/2

theorem exists_wall_disc_frame (P : AffineSubspace ℝ (Space 3)) [Nonempty P]
    (dim : finrank ℝ P.direction=2) {R : ℝ} (pos : 0 < R)
    {a : Space 3} (ha : a ∈ P) (near : ‖a‖ < R/2) : Nonempty (WallDiscFrame P R) := by
  let p := orthogonalProjection P (0 : Space 3)
  have pyth (x : P) : ‖(x : Space 3)‖^2=(dist x p)^2+‖(p : Space 3)‖^2 := by
    simpa only [dist_zero_right,dist_zero_left,pow_two,Subtype.dist_eq] using
      dist_sq_eq_dist_orthogonalProjection_sq_add_dist_orthogonalProjection_sq (0 : Space 3) x.property
  let h := ‖(p : Space 3)‖
  have hle : h ≤ ‖a‖ := by nlinarith only [pyth ⟨a,ha⟩,sq_nonneg (dist (⟨a,ha⟩ : P) p),norm_nonneg a,norm_nonneg (p : Space 3)]
  have room := hle.trans_lt near
  let ρ := Real.sqrt (R^2-h^2)
  have gap : 0 < R^2-h^2 := by nlinarith only [mul_pos (show 0 < R-h by linarith) (show 0 < R+h by dsimp only [h]; positivity)]
  have size : ρ^2=R^2-h^2 := Real.sq_sqrt gap.le
  have ρpos : 0 < ρ := Real.sqrt_pos.mpr gap
  have large : R/2 < ρ := by
    have bound := mul_pos (sub_pos.mpr room) (show 0 < R/2+h by dsimp only [h]; positivity)
    by_contra! small
    have bad := (sq_le_sq₀ ρpos.le (by positivity : 0 ≤ R/2)).mpr small
    nlinarith only [bound,size,bad,sq_pos_of_pos pos]
  let b := ((stdOrthonormalBasis ℝ P.direction).reindex (finCongr dim)).repr.symm
  let f := b.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ p)
  let e := (AffineEquiv.homothetyUnitsMulHom (0 : Space 2) (Units.mk0 ρ ρpos.ne')).trans f.toAffineEquiv
  have eval (x) : e x=f (ρ • x) := by simp [e,AffineMap.homothety_apply]
  have origin : e 0=p := by rw [eval,smul_zero]; simp [f,b,AffineIsometryEquiv.vaddConst]
  have distE (x y : Space 2) : dist (e x) (e y)=ρ*dist x y := by
    rw [eval,eval,f.dist_map,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg ρpos.le,dist_eq_norm]
  have normE (x) : ‖(e x : Space 3)‖^2=(ρ*‖x‖)^2+h^2 := by
    have eq := distE x 0
    rw [origin,dist_zero_right] at eq
    exact (pyth (e x)).trans (by rw [eq])
  refine ⟨⟨e,ρ,large,distE,?_,?_⟩⟩
  · intro x
    rw [mem_sphere_zero_iff_norm]
    constructor
    · intro eq
      have pythX := normE x
      rw [eq,mul_pow] at pythX
      have one : ‖x‖^2=1 := by
        apply mul_left_cancel₀ (a := ρ^2) (pow_ne_zero 2 ρpos.ne')
        nlinarith only [pythX,size]
      nlinarith only [one,norm_nonneg x]
    · intro eq
      have ht := normE x
      rw [eq,mul_one] at ht
      nlinarith only [ht,size,norm_nonneg (e x : Space 3),pos]
  · intro x small
    have bound : ρ*‖x‖ ≤ ‖(e x : Space 3)‖ := by
      nlinarith only [normE x,sq_nonneg h,norm_nonneg (e x : Space 3),mul_nonneg ρpos.le (norm_nonneg x)]
    by_contra! bad
    linarith only [bound,small,large,mul_le_mul_of_nonneg_left bad ρpos.le]

/-- A sphere-generated subset of the wall plane gives a planar
convex body with the generating circle required by the chord theorem. -/
theorem WallDiscFrame.pullback_body {P : AffineSubspace ℝ (Space 3)} [Nonempty P] {R : ℝ}
    (F : WallDiscFrame P R) {C : Set (Space 3)} (cv : Convex ℝ C) (comp : IsCompact C)
    (ne : C.Nonempty) (span : affineSpan ℝ C=P) (gen : C=convexHull ℝ (C ∩ sphere 0 R)) :
    ∃ K : Body 2, (K : Set (Space 2)) = (P.subtype.comp F.chart.toAffineMap) ⁻¹' C ∧
      (interior (K : Set (Space 2))).Nonempty ∧
      (K : Set (Space 2))=convexHull ℝ ((K : Set (Space 2)) ∩ sphere 0 1) := by
  let l := P.subtype.comp F.chart.toAffineMap
  let D := l ⁻¹' C
  let e := F.chart.toContinuousAffineEquiv.toHomeomorph
  have inPlane : C ⊆ P := span ▸ subset_affineSpan ℝ C
  have lifting (x : Space 3) (hx : x ∈ C) : l (F.chart.symm ⟨x,inPlane hx⟩)=x := by simp [l]
  have imageD : l '' D=C := Subset.antisymm (image_preimage_subset ..) (fun x hx =>
    ⟨_,(show l (F.chart.symm ⟨x,inPlane hx⟩) ∈ C by rwa [lifting x hx]),lifting x hx⟩)
  have closedD : IsCompact D := e.isCompact_preimage.mpr (P.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage comp)
  let K : Body 2 := ⟨D,cv.affine_preimage l,closedD,image_nonempty.mp (imageD.symm ▸ ne)⟩
  have di : (interior (Subtype.val ⁻¹' C : Set P)).Nonempty := by
    subst P
    exact image_nonempty.mp (Set.Nonempty.intrinsicInterior cv ne)
  have interiorK : (interior (K : Set (Space 2))).Nonempty := by
    change (interior (e ⁻¹' (Subtype.val ⁻¹' C : Set P))).Nonempty
    rw [← e.preimage_interior]
    exact e.surjective.nonempty_preimage.mpr di
  refine ⟨K,rfl,interiorK,?_⟩
  have circle : l '' (D ∩ sphere 0 1)=C ∩ sphere 0 R := by
    ext x
    constructor
    · rintro ⟨z,⟨hz,hz'⟩,rfl⟩
      exact ⟨hz,(F.sphere_chart z).mpr (mem_sphere_zero_iff_norm.mp hz')⟩
    · intro hx
      obtain ⟨z,hz,rfl⟩ := imageD.symm ▸ hx.1
      exact ⟨z,⟨hz,mem_sphere_zero_iff_norm.mpr ((F.sphere_chart z).mp hx.2)⟩,rfl⟩
  have inj : Function.Injective l := Subtype.val_injective.comp F.chart.injective
  apply Set.image_injective.mpr inj
  change l '' D=l '' convexHull ℝ (D ∩ sphere 0 1)
  rw [l.image_convexHull,circle,imageD,← gen]

end AFEquality.Parabolic
