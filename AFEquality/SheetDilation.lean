/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledQuadricNullChart
import AFEquality.RulingGapContacts
import AFEquality.SheetBendSelection

/-! The anisotropic change of coordinates and compact bounds in the sheet
limit. The transverse normalization is measured by the bend of the
double entry after subtraction of a supporting plane. -/

noncomputable section
namespace AFEquality.Parabolic
open Set RuledQuadric
open scoped Topology

def sheetDilation (c δ : ℝ) (x : Space 3) : Space 3 :=
  xyz (x 0) (c+δ*x 1) (c*x 0+δ*x 2)

@[simp] theorem sheetDilation_grid (c δ s t : ℝ) :
    sheetDilation c δ (gridPoint s t) = gridPoint s (c+δ*t) := by
  ext j
  fin_cases j <;> simp [sheetDilation,gridPoint] <;> ring

@[simp] theorem height_sheetDilation (c δ : ℝ) (x : Space 3) :
    height (sheetDilation c δ x) = δ*height x := by simp [sheetDilation,height]; ring

def sheetTransformation (c δ : ℝ) (hd : δ≠0) : Transformation where
  toFun p := (xyz (p.1 0) (c*p.2+δ*p.1 1) (c*p.1 0+δ*p.1 2),p.2)
  invFun p := (xyz (p.1 0) ((p.1 1-c*p.2)/δ) ((p.1 2-c*p.1 0)/δ),p.2)
  left_inv p := by
    refine Prod.ext ?_ rfl
    ext j
    fin_cases j <;> simp <;> field_simp <;> ring
  right_inv p := by
    refine Prod.ext ?_ rfl
    ext j
    fin_cases j <;> simp <;> field_simp <;> ring
  map_add' p q := by
    refine Prod.ext ?_ rfl
    ext j
    fin_cases j <;> simp [PiLp.add_apply] <;> ring
  map_smul' a p := by
    refine Prod.ext ?_ rfl
    ext j
    fin_cases j <;> simp [PiLp.smul_apply] <;> ring

@[simp] theorem weight_sheetTransformation (c δ : ℝ) (hd : δ≠0) (x : Space 3) :
    weight (sheetTransformation c δ hd) x = 1 := rfl

@[simp] theorem chart_sheetTransformation (c δ : ℝ) (hd : δ≠0) (x : Space 3) :
    chart (sheetTransformation c δ hd) x = sheetDilation c δ x := by
  simp [chart,sheetDilation,sheetTransformation,weight]

@[simp] theorem perspective_sheetTransformation (c δ : ℝ) (hd : δ≠0) (g : Space 3 → ℝ) (x : Space 3) :
    perspective (sheetTransformation c δ hd) g x = g (sheetDilation c δ x) := by simp [perspective]

/-- Normalization at the ruling center by its supporting affine function. -/
def sheetRemainder (g : Space 3 → ℝ) (c : ℝ) (p : RuledSlope) (x : Space 3) :=
  g x - (g (gridPoint 0 c)+p (x-gridPoint 0 c))

theorem sheetRemainder_nonneg {Ω : Set (Space 3)} {g : Space 3 → ℝ} {c : ℝ} {p : RuledSlope}
    (hp : p∈subgradOn Ω g (gridPoint 0 c)) {x : Space 3} (hx : x∈Ω) : 0≤sheetRemainder g c p x :=
  sub_nonneg.mpr (hp x hx)

theorem sheetRemainder_affine {N : Set (Space 3)} {g : Space 3 → ℝ} (aff : affineOnDoubleRulings N g)
    (c : ℝ) (p : RuledSlope) : affineOnDoubleRulings N (sheetRemainder g c p) := by
  intro t
  obtain ⟨a,b,row⟩ := aff t
  refine ⟨a-p (ruling t),b-g (gridPoint 0 c)-p (gridPoint 0 t)+p (gridPoint 0 c),?_⟩
  intro s hs
  have line : gridPoint s t=gridPoint 0 t+s • ruling t := by
    ext j
    fin_cases j <;> simp [gridPoint,ruling,PiLp.add_apply,PiLp.smul_apply]
  unfold sheetRemainder
  rw [row s hs,map_sub,line,map_add,map_smul,smul_eq_mul]
  ring

theorem sheetRemainder_bend (g : Space 3 → ℝ) (c d : ℝ) (p : RuledSlope) :
    sheetRemainder g c p (gridPoint 0 (c+d)) + sheetRemainder g c p (gridPoint 0 (c-d)) =
      lineBend (fun t => g (gridPoint 0 t)) d c := by
  have eq (v : ℝ) : gridPoint 0 (c+v)-gridPoint 0 c=v • probe 0 := by
    ext j
    fin_cases j <;> simp [gridPoint,probe,PiLp.sub_apply,PiLp.smul_apply]
  simp only [sheetRemainder,eq,show gridPoint 0 (c-d)-gridPoint 0 c = (-d) • probe 0 by
    simpa only [sub_eq_add_neg] using eq (-d),map_smul,smul_eq_mul,lineBend]
  ring

/-- A supporting plane and a one-dimensional second difference control
the original function on all four corners of a full-dimensional tetrahedron. -/
theorem sheetRemainder_grid_corners {Ω N : Set (Space 3)} (inc : N ⊆ Ω) {g : Space 3 → ℝ}
    (aff : affineOnDoubleRulings N g) {p : RuledSlope} {c L d : ℝ} (hp : p∈subgradOn Ω g (gridPoint 0 c))
    (patch : ∀ s ∈ ({-L,L,0} : Set ℝ), ∀ t ∈ ({c-d,c+d} : Set ℝ), gridPoint s t ∈ N)
    {s t : ℝ} (hs : s∈({-L,L} : Set ℝ)) (ht : t∈({c-d,c+d} : Set ℝ)) :
    sheetRemainder g c p (gridPoint s t) ≤ 2*lineBend (fun v => g (gridPoint 0 v)) d c := by
  let h := sheetRemainder g c p
  have nn (s) (hs : s∈({-L,L,0} : Set ℝ)) (t) (ht : t∈({c-d,c+d} : Set ℝ)) :
      0 ≤ h (gridPoint s t) := sheetRemainder_nonneg hp (inc (patch s hs t ht))
  have center : h (gridPoint 0 t) ≤ lineBend (fun v => g (gridPoint 0 v)) d c := by
    rw [← sheetRemainder_bend _ _ _ p]
    rcases ht with ht | ht
    · rw [ht]
      linarith only [nn 0 (by simp) (c+d) (by simp)]
    · rw [mem_singleton_iff.mp ht]
      linarith only [nn 0 (by simp) (c-d) (by simp)]
  obtain ⟨a,b,row⟩ := sheetRemainder_affine aff c p t
  have val (s) (h : s ∈ ({-L,L,0} : Set ℝ)) := row s (patch s h t ht)
  have hl := nn (-L) (by simp) t ht
  have hr := nn L (by simp) t ht
  change 0≤sheetRemainder g c p _ at hl hr
  change sheetRemainder g c p _ ≤ _ at center
  rw [val 0 (by simp),mul_zero,zero_add] at center
  rw [val (-L) (by simp),mul_neg] at hl
  rw [val L (by simp)] at hr
  rcases hs with hs | hs
  · rw [hs,val (-L) (by simp),mul_neg]
    linarith
  · rw [mem_singleton_iff.mp hs,val L (by simp)]
    linarith

end AFEquality.Parabolic
