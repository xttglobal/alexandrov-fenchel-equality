/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SlopeBoxMass

/-! Coordinate faces and tilted minima for finite-dimensional rectangular
tests of Alexandrov mass. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {n : ℕ}

def centeredBox (z r : Fin n → ℝ) := coordinateBox (z-r) (z+r)

theorem mem_centeredBox {z r : Fin n → ℝ} {x : Space n} :
    x∈centeredBox z r ↔ ∀ j, z j-r j ≤ x j ∧ x j ≤ z j+r j :=
  ⟨fun h j => ⟨h.1 j,h.2 j⟩,fun h => ⟨fun j => (h j).1,fun j => (h j).2⟩⟩

theorem box_face_of_not_interior {z r : Fin n → ℝ} {x : Space n}
    (hx : x∈centeredBox z r) (outside : x∉interior (centeredBox z r)) :
    ∃ j, x j=z j-r j ∨ x j=z j+r j := by
  by_contra! missing
  let O := ⋂ j, (fun x : Space n => x j) ⁻¹' Ioo (z j-r j) (z j+r j)
  have op : IsOpen O := isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ j)
  have sub : O⊆centeredBox z r := fun y hy => mem_centeredBox.mpr
    (fun j => ⟨(mem_iInter.mp hy j).1.le,(mem_iInter.mp hy j).2.le⟩)
  apply outside (interior_maximal sub op (mem_iInter.mpr fun j => ?_))
  exact ⟨lt_of_le_of_ne ((mem_centeredBox.mp hx j).1) (missing j).1.symm,
    lt_of_le_of_ne ((mem_centeredBox.mp hx j).2) (missing j).2⟩

def boxReset (z : Fin n → ℝ) (j : Fin n) (x : Space n) :=
  x-(x j-z j) • EuclideanSpace.single j 1

@[simp] theorem boxReset_same (z : Fin n → ℝ) (j : Fin n) (x : Space n) : boxReset z j x j=z j := by
  simp [boxReset,PiLp.sub_apply,PiLp.smul_apply]

theorem boxReset_other (z : Fin n → ℝ) {j k : Fin n} (ne : k≠j) (x : Space n) : boxReset z j x k=x k := by
  simp [boxReset,PiLp.sub_apply,PiLp.smul_apply,ne,Ne.symm ne]

theorem boxReset_mem {z r : Fin n → ℝ} (nn : ∀ j, 0≤r j) {x : Space n} (hx : x∈centeredBox z r) (j : Fin n) :
    boxReset z j x∈centeredBox z r := by
  apply mem_centeredBox.mpr
  intro l
  rcases eq_or_ne l j with rfl|ne
  · rw [boxReset_same]; constructor <;> linarith [nn l]
  · rw [boxReset_other _ ne]; exact mem_centeredBox.mp hx l

/-- Face gaps against the specified slope box place all its tilts in the
subgradient image, without any assumption that the function is smooth. -/
theorem box_mass_of_face_gaps {Ω D : Set (Space n)} (op : IsOpen Ω) {z r : Fin n → ℝ}
    (nn : ∀ j, 0≤r j) (inc : centeredBox z r⊆Ω) (inside : interior (centeredBox z r)⊆D)
    (dc : IsCompact (closure D)) (di : closure D ⊆ Ω) {f : Space n → ℝ} (cv : ConvexOn ℝ Ω f)
    (l h : Fin n → ℝ) (order : l≤h)
    (gap : ∀ p∈coordinateBox l h, ∀ x∈centeredBox z r, ∀ j,
      x j=z j-r j ∨ x j=z j+r j → f (boxReset z j x)+(x j-z j)*p j < f x) :
    ∏ j, (h j-l j) ≤ mongeAmpereMass Ω D f := by
  have center : WithLp.toLp 2 z ∈ centeredBox z r := mem_centeredBox.mpr (fun j => by
    change z j-r j ≤ z j ∧ z j ≤ z j+r j; constructor <;> linarith [nn j])
  apply box_le_mongeAmpereMass op (isCompact_coordinateBox _ _) ⟨_,center⟩ inc inside dc di cv l h order
  intro p hp x hx out
  obtain ⟨j,face⟩ := box_face_of_not_interior hx out
  refine ⟨boxReset z j x,boxReset_mem nn hx j,?_⟩
  have val : ⟪p,boxReset z j x⟫ = ⟪p,x⟫-(x j-z j)*p j := by
    simp [boxReset,inner_sub_right,real_inner_smul_right,EuclideanSpace.inner_single_right]
  rw [val]
  linarith only [gap p hp x hx j face]

/-- A strict centered bend leaves a whole interval of supporting tilts
with a common positive margin at both ends of the comparison interval. -/
theorem strict_bend_tilt_interval {A : ℝ → ℝ} {c r : ℝ} (hr : 0<r) (bend : 2*A c<A (c-r)+A (c+r)) :
    ∃ l h d : ℝ, l<h ∧ 0<d ∧ ∀ p∈Icc l h,
      A c+(-r)*p+d ≤ A (c-r) ∧ A c+r*p+d ≤ A (c+r) := by
  let d := (A (c-r)+A (c+r)-2*A c)/4
  have dp : 0<d := by dsimp [d]; linarith
  let l := (A c+d-A (c-r))/r
  let h := (A (c+r)-A c-d)/r
  refine ⟨l,h,d,?_,dp,?_⟩
  · apply (div_lt_div_iff_of_pos_right hr).mpr
    dsimp [d]; linarith
  · intro p hp
    have lo := (div_le_iff₀ hr).mp hp.1
    have hi := (le_div_iff₀ hr).mp hp.2
    constructor <;> nlinarith only [lo,hi]

end AFEquality
