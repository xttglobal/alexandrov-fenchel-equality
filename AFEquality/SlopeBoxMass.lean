/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChartMassLimits
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Rectangular estimates for the Alexandrov mass. These record the
different rates of growth along the three axes in a separated sum. -/

noncomputable section
namespace AFEquality
open Set Metric MeasureTheory
open scoped RealInnerProductSpace
variable {n : ℕ}

def coordinateBox (l h : Fin n → ℝ) : Set (Space n) :=
  (WithLp.ofLp : Space n → Fin n → ℝ) ⁻¹' Icc l h

theorem isCompact_coordinateBox (l h : Fin n → ℝ) : IsCompact (coordinateBox l h) := by
  have eq : coordinateBox l h = WithLp.toLp 2 '' Icc l h := by
    ext x
    exact ⟨fun hx => ⟨x.ofLp,hx,rfl⟩,fun ⟨_,hx,e⟩ => e ▸ hx⟩
  rw [eq]
  exact isCompact_Icc.image (PiLp.continuous_toLp 2 _)

theorem volumeReal_coordinateBox (l h : Fin n → ℝ) (order : l≤h) :
    volume.real (coordinateBox l h) = ∏ i, (h i-l i) := by
  rw [Measure.real,coordinateBox,(PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    isClosed_Icc.measurableSet.nullMeasurableSet,Real.volume_Icc_pi_toReal order]

/-- Bounds in each coordinate follow by testing both coordinate translates
in the convexity domain. They bound the measure of the whole slope image. -/
theorem mongeAmpereMass_le_box {Ω D : Set (Space n)} {f : Space n → ℝ} {r : ℝ}
    (hr : 0<r) (M : Fin n → ℝ) (nn : ∀ i, 0≤M i)
    (sides : ∀ x ∈ D, ∀ i : Fin n, ∀ t ∈ ({-r,r} : Set ℝ),
      x+t • EuclideanSpace.single i 1 ∈ Ω ∧
      f (x+t • EuclideanSpace.single i 1)-f x ≤ r*M i) :
    mongeAmpereMass Ω D f ≤ ∏ i, 2*M i := by
  let B := coordinateBox (-M) M
  have sub : {p : Space n | innerSL ℝ p ∈ subgradientImage Ω D f} ⊆ B := by
    rintro p ⟨x,hx,hp⟩
    have bound (i : Fin n) (t : ℝ) (ht : t∈({-r,r} : Set ℝ)) : t*p i ≤ r*M i := by
      obtain ⟨hy,upper⟩ := sides x hx i t ht
      have b := hp _ hy
      simp only [add_sub_cancel_left,map_smul,innerSL_apply_apply,EuclideanSpace.inner_single_right,
        conj_trivial,one_mul,smul_eq_mul] at b
      linarith
    constructor
    · intro i
      have b := bound i (-r) (by simp)
      change -(M i) ≤ p i
      apply (mul_le_mul_iff_right₀ hr).mp
      linarith [mul_neg r (M i),neg_mul r (p i)]
    · intro i
      exact (mul_le_mul_iff_right₀ hr).mp (bound i r (by simp))
  have order : -M≤M := fun j => neg_le_self (nn j)
  have b := measureReal_mono (μ := volume) sub (isCompact_coordinateBox (-M) M).measure_lt_top.ne
  rw [show volume.real B=∏ i, 2*M i by dsimp only [B]; rw [volumeReal_coordinateBox _ _ order]; simp [two_mul]] at b
  exact b

/-- Every tilt which avoids minimizing on the boundary has an interior
supporting slope. Compactness of a larger window makes its Monge–Ampère
mass finite. -/
theorem box_le_mongeAmpereMass {Ω D K : Set (Space n)} (op : IsOpen Ω) (compact : IsCompact K)
    (hn : K.Nonempty) (inc : K⊆Ω) (target : interior K⊆D) (dc : IsCompact (closure D)) (di : closure D⊆Ω)
    {f : Space n → ℝ} (cv : ConvexOn ℝ Ω f) (l h : Fin n → ℝ) (order : l≤h)
    (gap : ∀ p ∈ coordinateBox l h, ∀ x ∈ K, x∉interior K → ∃ z ∈ K,
      f z-⟪p,z⟫ < f x-⟪p,x⟫) :
    (∏ j, (h j-l j)) ≤ mongeAmpereMass Ω D f := by
  let A := {p : Space n | innerSL ℝ p ∈ subgradientImage Ω D f}
  have sub : coordinateBox l h ⊆ A := by
    intro p hp
    have c := (cv.continuousOn op).sub (innerSL ℝ p).continuous.continuousOn
    obtain ⟨x,hx,min⟩ := compact.exists_isMinOn hn (c.mono inc)
    have inside : x∈interior K := by
      by_contra out
      obtain ⟨z,hz,strict⟩ := gap p hp x hx out
      exact strict.not_ge (min hz)
    refine ⟨x,target inside,(subgradOn_iff_min ..).mpr ?_⟩
    exact IsMinOn.of_isLocalMinOn_of_convexOn (inc hx)
      ((min.isLocalMin (mem_interior_iff_mem_nhds.mp inside)).on Ω)
      (cv.sub ((innerSL ℝ p).toLinearMap.concaveOn cv.1))
  obtain ⟨R,bd⟩ := bounded_subgradOn op dc di cv
  have limited : A ⊆ closedBall 0 R := by
    rintro p ⟨x,hx,hp⟩
    have h := bd _ (subset_closure hx) _ hp
    rw [mem_closedBall_zero_iff]
    have e : (InnerProductSpace.toDual ℝ (Space n)) p = innerSL ℝ p := rfl
    simpa only [← e,LinearIsometryEquiv.norm_map] using h
  exact (volumeReal_coordinateBox _ _ order).symm.le.trans
    (measureReal_mono sub ((measure_mono limited).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne)

end AFEquality
