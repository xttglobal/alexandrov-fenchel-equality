/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ConjugateHessianDisintegrationTests

/-! Finite nonzero primal label measure and its positive affine matrix pencil. -/

noncomputable section
namespace AFEquality.ConjugateHessianDisintegration.Source
open Set Metric Filter MeasureTheory Matrix Extrusion WallEdge NullExtremeInterior
open scoped Topology
variable {Ω : Set (Space 3)} {f : Space 3 → ℝ} {P : ChordPatch Ω f} (S : Source P)

def Y := ball (0 : Space 2) S.radius
def I := Ioo (-S.radius) S.radius
def G := (S.F 0).point ⁻¹' S.Y
def N := (fun q : Space 2 × ℝ => chartPoint P.w q.1 q.2) '' (S.Y ×ˢ S.I)
def β := labelMeasure S.W 0 (S.F (-S.radius)) (S.F S.radius) (S.F 0).point S.G
instance : IsFiniteMeasure S.β := by unfold β; infer_instance
def L := endpointDensity S.W 0 (S.F (-S.radius)) (S.F 0).point S.G S.β
def R := endpointDensity S.W 0 (S.F S.radius) (S.F 0).point S.G S.β
def E₀ (y : Space 2) := intercept (S.L y) (S.R y)
def E₁ (y : Space 2) := slope S.radius (S.L y) (S.R y)

private theorem heights : (0:ℝ) ∈ Icc (-S.radius) S.radius ∧
    -S.radius ∈ Icc (-S.radius) S.radius ∧ S.radius ∈ Icc (-S.radius) S.radius :=
  ⟨⟨neg_nonpos.mpr S.pos.le,S.pos.le⟩,⟨le_rfl,by linarith [S.pos]⟩,⟨by linarith [S.pos],le_rfl⟩⟩

theorem base_inside (y : Space 2) (hy : y ∈ S.Y) : atHeight y 0 ∈ P.O := by
  simpa [chartPoint] using S.fit y hy 0 S.heights.1

theorem open_N : IsOpen S.N :=
  P.open_box_image isOpen_ball isOpen_Ioo S.base_inside fun y hy s hs => S.fit y hy s (Ioo_subset_Icc_self hs)

theorem N_inside : S.N ⊆ P.O := by
  rintro _ ⟨⟨y,s⟩,⟨hy,hs⟩,rfl⟩
  exact S.fit _ hy _ (Ioo_subset_Icc_self hs)

theorem β_carried : ∀ᵐ y ∂S.β, y ∈ S.Y :=
  labelMeasure_carried _ _ _ _ isOpen_ball.measurableSet (S.F 0).continuous_point.measurable

theorem β_ne_zero : S.β ≠ 0 := by
  have middle (h : ℝ) (hh : h ∈ Icc (-S.radius) S.radius)
      (p : Space 2) (hp : p ∈ S.G) : (S.F h).point p = (S.F 0).point p+h • P.w ((S.F 0).point p) := by
    have z := S.transport h hh ((S.F 0).point p) hp
    exact (S.F 0).point_transport (S.F h) (interior_subset (S.base hp)) _ _ (interior_subset z.1) z.2 rfl
  refine labelMeasure_ne_zero (S.F 0) (S.V 0) S.W 0 0 (S.primal 0) isOpen_ball (convex_ball ..)
    (half_pos S.pos) ?_ ((S.interior_primal 0 S.heights.1).symm ▸ S.base) S.base S.dual
    (fun _ _ => (S.primal_eq 0 S.heights.1) ▸ EventuallyEq.rfl) (1/2) (1/2) ?_
  · intro t ht
    change WallEdge.point t 0 ∈ ball (0 : Space 2) S.radius
    have z : (EuclideanSpace.single (1 : Fin 2) (0:ℝ) : Space 2)=0 := by ext j; simp
    simp only [WallEdge.point,z,add_zero,mem_ball_zero_iff,
      EuclideanSpace.norm_single,Real.norm_eq_abs]
    exact (abs_le.mpr ht).trans_lt (half_lt_self S.pos)
  · intro p hp
    rw [middle _ S.heights.2.1 p hp,middle _ S.heights.2.2 p hp]
    module

theorem E₀_measurable (a b : Fin 2) : Measurable (fun y => S.E₀ y a b) :=
  measurable_const.mul ((SignedMeasure.measurable_rnDeriv _ _).add (SignedMeasure.measurable_rnDeriv _ _))

theorem E₁_measurable (a b : Fin 2) : Measurable (fun y => S.E₁ y a b) :=
  measurable_const.mul ((SignedMeasure.measurable_rnDeriv _ _).sub (SignedMeasure.measurable_rnDeriv _ _))

theorem E₀_integrable (a b : Fin 2) : Integrable (fun y => S.E₀ y a b) S.β :=
  ((SignedMeasure.integrable_rnDeriv _ _).add (SignedMeasure.integrable_rnDeriv _ _)).const_mul _

theorem E₁_integrable (a b : Fin 2) : Integrable (fun y => S.E₁ y a b) S.β :=
  ((SignedMeasure.integrable_rnDeriv _ _).sub (SignedMeasure.integrable_rnDeriv _ _)).const_mul _

theorem coefficients_symmetric (y : Space 2) : (S.E₀ y).IsSymm ∧ (S.E₁ y).IsSymm := by
  have mg := (S.F 0).continuous_point.measurable
  have mG : MeasurableSet S.G := mg isOpen_ball.measurableSet
  have hl : (S.L y).IsSymm := endpointDensity_symm S.W 0 _ mg mG S.β y
  have hr : (S.R y).IsSymm := endpointDensity_symm S.W 0 _ mg mG S.β y
  constructor <;> ext a b <;> simp [E₀,E₁,intercept,slope,hl.apply a b,hr.apply a b] <;> ring

theorem positive_pencil : ∀ᵐ y ∂S.β, ∀ s ∈ S.I,
    (S.E₀ y+s • S.E₁ y).PosSemidef ∧ 0 < (S.E₀ y+s • S.E₁ y).trace := by
  have mg := (S.F 0).continuous_point.measurable
  have mG : MeasurableSet S.G := mg isOpen_ball.measurableSet
  filter_upwards [endpointDensity_psd S.W 0 (S.F (-S.radius)) mg mG S.β (Measure.le_add_right le_rfl),
    endpointDensity_psd S.W 0 (S.F S.radius) mg mG S.β (Measure.le_add_left le_rfl),
    endpointDensity_totalTrace S.W 0 (S.F (-S.radius)) (S.F S.radius) mg mG] with y hl hr tr
  exact fun s hs => pencil_positive S.pos hl hr tr s hs

end AFEquality.ConjugateHessianDisintegration.Source
