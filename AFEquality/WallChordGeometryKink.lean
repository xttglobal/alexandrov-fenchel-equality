/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallChordGeometryBall
import AFEquality.WallCutContact
import AFEquality.ContactHugging

/-! Apply the local classification to the two singleton subgradient
cuts. An off-plane center gives a smaller disc in the wall plane.
The generation condition is stated on the ambient ball and sphere. -/

noncomputable section
namespace AFEquality.Extrusion.WallCut
open Set Metric Parabolic WallLeaf MixedChartWindow

theorem Kink.disc_hypotheses {W : MixedChartWindow 3} {g : W.Entry} (h : Kink W g)
    {c : Space 2} {R : ℝ} (domain : MapsTo plane (closedBall c R) W.domain)
    (generated : h.flat ∩ ball c R ⊆ convexHull ℝ (h.flat ∩ sphere c R)) :
    CircleGeneratedFlatInBall c R h.flat := by
  refine ⟨(convex_contactSet g.property h.mid).affine_preimage plane.toAffineMap,?_,generated⟩
  have closed := (compact_clipped_contact W.isOpen ((isCompact_closedBall c R).image
    plane_embedding.continuous) (image_subset_iff.mpr domain) g.property h.mid).isClosed
  have pull := closed.preimage plane_embedding.continuous
  rw [preimage_inter,preimage_image_eq _ plane_embedding.injective,inter_comm] at pull
  exact pull

private theorem plane_slice_dist (z : Space 2) (b : Space 3) :
    dist (plane z) b ^ 2 = (b 0)^2 + dist z (projection b)^2 := by
  have last : Fin.cons (α := fun _ : Fin 3 => ℝ) 0 (WithLp.ofLp z) (2 : Fin 3) = z 1 := rfl
  simp [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,Fin.sum_univ_two,
    plane,projection,insertZero,dropCoordinate,PiLp.sub_apply,last]
  <;> ring

/-- The open disc, closed disc and circle come from the same off-center
three-dimensional ball, at their Euclidean radius. -/
theorem wall_ball_section {b : Space 3} {r : ℝ} {y : Space 2} (hy : plane y ∈ ball b r) :
    let R := Real.sqrt (r^2-(b 0)^2)
    0 < R ∧ plane ⁻¹' ball b r = ball (projection b) R ∧
      plane ⁻¹' closedBall b r = closedBall (projection b) R ∧
      plane ⁻¹' sphere b r = sphere (projection b) R := by
  intro R
  have h := mem_ball.mp hy
  have pos := dist_nonneg.trans_lt h
  have gap : 0 < r^2-(b 0)^2 := by
    linarith only [plane_slice_dist y b,(sq_lt_sq₀ dist_nonneg pos.le).mpr h,sq_nonneg (dist y (projection b))]
  have sq : R^2 = r^2-(b 0)^2 := Real.sq_sqrt gap.le
  have rp : 0 < R := Real.sqrt_pos.mpr gap
  have le (x : Space 2) : dist (plane x) b ≤ r ↔ dist x (projection b) ≤ R := by
    calc
      _ ↔ dist (plane x) b ^ 2 ≤ r^2 := (sq_le_sq₀ dist_nonneg pos.le).symm
      _ ↔ dist x (projection b)^2 ≤ R^2 := by rw [sq,plane_slice_dist]; constructor <;> intro hx <;> linarith
      _ ↔ _ := sq_le_sq₀ dist_nonneg rp.le
  have lt (x : Space 2) : dist (plane x) b < r ↔ dist x (projection b) < R := by
    calc
      _ ↔ dist (plane x) b ^ 2 < r^2 := (sq_lt_sq₀ dist_nonneg pos.le).symm
      _ ↔ dist x (projection b)^2 < R^2 := by rw [sq,plane_slice_dist]; constructor <;> intro hx <;> linarith
      _ ↔ _ := sq_lt_sq₀ dist_nonneg rp.le
  exact ⟨rp,Set.ext lt,Set.ext le,Set.ext fun x => by
    change dist (plane x) b = r ↔ dist x (projection b) = R
    exact ⟨fun h => ((le x).mp h.le).eq_of_not_lt (fun k => h.not_lt ((lt x).mpr k)),
      fun h => ((le x).mpr h.le).eq_of_not_lt (fun k => h.not_lt ((lt x).mp k))⟩⟩

private theorem Kink.generated_on_section {W : MixedChartWindow 3} {g : W.Entry} (h : Kink W g)
    {b : Space 3} {r : ℝ} {c : Space 2} {R : ℝ}
    (disc : plane ⁻¹' ball b r = ball c R) (circle : plane ⁻¹' sphere b r = sphere c R)
    (generated : contactSet W.domain g.val h.mid ∩ ball b r ⊆
      convexHull ℝ (contactSet W.domain g.val h.mid ∩ sphere b r)) :
    h.flat ∩ ball c R ⊆ convexHull ℝ (h.flat ∩ sphere c R) := by
  intro z hz
  have body := generated ⟨hz.1,(Set.ext_iff.mp disc z).mpr hz.2⟩
  have push := mem_image_of_mem projection body
  rw [projection.image_convexHull] at push
  rw [show projection (plane z) = z from drop_insertZero _ _] at push
  refine convexHull_mono ?_ push
  rintro _ ⟨v,⟨vf,vs⟩,rfl⟩
  obtain ⟨p,hp,rfl⟩ := h.image_flat.symm ▸ vf
  rw [show projection (plane p) = p from drop_insertZero _ _]
  exact ⟨hp,(Set.ext_iff.mp circle p).mp vs⟩

/-- The spatial boundary-hull condition on a single middle-slope contact
supplies all planar hypotheses for both point and whole-edge arguments. -/
theorem Kink.disc_hypotheses_of_spatial_ball {W : MixedChartWindow 3} {g : W.Entry} (k : Kink W g)
    {b : Space 3} {r : ℝ} (domain : closedBall b r ⊆ W.domain)
    (generated : contactSet W.domain g.val k.mid ∩ ball b r ⊆
      convexHull ℝ (contactSet W.domain g.val k.mid ∩ sphere b r))
    {y : Space 2} (inside : plane y ∈ ball b r) :
    CircleGeneratedFlatInBall (projection b) (Real.sqrt (r^2-(b 0)^2)) k.flat := by
  obtain ⟨_,disc,closed,circle⟩ := wall_ball_section inside
  exact k.disc_hypotheses (fun z hz => domain ((Set.ext_iff.mp closed z).mpr hz))
    (k.generated_on_section disc circle generated)

/-- Classification of two kinked flats in an ambient ball, with the
boundary-hull inclusions of their two contact sets. -/
theorem classify_kink_wall_point {W : MixedChartWindow 3} {f g : W.Entry}
    (kf : Kink W f) (kg : Kink W g) {b : Space 3} {r : ℝ}
    (domain : closedBall b r ⊆ W.domain)
    (ef : contactSet W.domain f.val kf.mid ∩ ball b r ⊆
      convexHull ℝ (contactSet W.domain f.val kf.mid ∩ sphere b r))
    (eg : contactSet W.domain g.val kg.mid ∩ ball b r ⊆
      convexHull ℝ (contactSet W.domain g.val kg.mid ∩ sphere b r))
    (full : (interior ((kf.flat ∩ kg.flat) ∩ plane ⁻¹' ball b r)).Nonempty)
    {y : Space 2} (inside : plane y ∈ ball b r) :
    WallPointTypeInBall (projection b) (Real.sqrt (r^2-(b 0)^2)) kf.flat kg.flat y := by
  have disc := (wall_ball_section inside).2.1
  exact classify_wall_point_in_ball (kf.disc_hypotheses_of_spatial_ball domain ef inside)
    (kg.disc_hypotheses_of_spatial_ball domain eg inside) (disc ▸ full)
    ((Set.ext_iff.mp disc y).mp inside)

end AFEquality.Extrusion.WallCut
