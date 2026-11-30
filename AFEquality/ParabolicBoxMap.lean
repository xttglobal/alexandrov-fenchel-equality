/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.EnvelopeCrossing
import AFEquality.CubeContactValues

/-! Linear coordinates carrying the unit three-cube to a parabolic box.
Subgradient and flat conditions are transported in the original slopes. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Cubical
local notation "X" => Fin 3 → ℝ

def boxWidth (r : ℝ) (j : Fin 3) : ℝ := if j=2 then 2*r^2 else r
private theorem boxWidth_pos {r : ℝ} (hr : 0 < r) (i : Fin 3) : 0 < boxWidth r i := by
  simp only [boxWidth]
  split <;> positivity

def boxCoordinates (r : ℝ) (hr : 0 < r) : X ≃L[ℝ] Space 3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => WithLp.toLp 2 (fun i => boxWidth r i*x i)
      invFun := fun z i => z i / boxWidth r i
      left_inv := by intro x; funext i; exact mul_div_cancel_left₀ _ (boxWidth_pos hr i).ne'
      right_inv := by intro z; ext i; exact mul_div_cancel₀ _ (boxWidth_pos hr i).ne'
      map_add' := by intro x y; ext i; exact mul_add ..
      map_smul' := by intro a x; ext i; change _*(a*x i) = a*(_*x i); ring }

theorem boxCoordinates_in {r : ℝ} (hr : 0 < r) {x : X} (hx : x ∈ cube (Fin 3)) :
    boxCoordinates r hr x ∈ parabolicBox r := by
  have bound (j) : |boxCoordinates r hr x j| ≤ boxWidth r j := by
    change |boxWidth r j*x j| ≤ boxWidth r j
    rw [abs_mul,abs_of_pos (boxWidth_pos hr j)]
    simpa using mul_le_mul_of_nonneg_left (abs_le.mpr (mem_cube.mp hx j)) (boxWidth_pos hr j).le
  exact ⟨by simpa [boxWidth] using bound 0,by simpa [boxWidth] using bound 1,
    by simpa [boxWidth] using bound 2⟩

theorem subgrad_pullback {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (e : E ≃L[ℝ] V) (Ω : Set V) (φ : V → ℝ) (x : E)
    (p : E →L[ℝ] ℝ) : p ∈ subgradOn (e ⁻¹' Ω) (φ ∘ e) x ↔
      p.comp e.symm.toContinuousLinearMap ∈ subgradOn Ω φ (e x) := by
  constructor
  · intro h y hy
    have h' := h (e.symm y) (show e (e.symm y) ∈ Ω by rwa [e.apply_symm_apply])
    simpa [Function.comp_def] using h'
  · intro h y hy
    simpa [Function.comp_def] using h (e y) hy

theorem flatDirections_pullback {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (e : E ≃L[ℝ] V) (Ω : Set V) (φ : V → ℝ) (x d : E) :
    d ∈ flatDirectionsOn (e ⁻¹' Ω) (φ ∘ e) x ↔ e d ∈ flatDirectionsOn Ω φ (e x) := by
  simp only [flatDirectionsOn,mem_setOf_eq,mem_preimage,Function.comp_apply,map_sub,map_add,map_smul]

/-- A crossing of a cube facet pair would give a contact crossing in the
original parabolic box, in the very same supporting covector after pullback. -/
theorem no_crossing_in_cube_coordinates {Ω : Set (Space 3)} {r : ℝ} (hr : 0 < r)
    (hin : parabolicBox r ⊆ Ω) (F : Fin 3 → Space 3 → ℝ)
    (no : ∀ i p x, x ∈ parabolicBox r → x i = -boxWidth r i → ∀ y, y ∈ parabolicBox r →
      y i = boxWidth r i → x ∈ contactSet Ω (F i) p → y ∈ contactSet Ω (F i) p → False) :
    let e := boxCoordinates r hr
    ∀ i x, x ∈ cube (Fin 3) → x i = -1 → ∀ y, y ∈ cube (Fin 3) → y i = 1 →
      Disjoint (subgradOn (e ⁻¹' Ω) (F i ∘ e) x) (subgradOn (e ⁻¹' Ω) (F i ∘ e) y) := by
  intro e i x hx left y hy right
  apply Set.disjoint_left.mpr
  intro p px py
  have bx := boxCoordinates_in hr hx
  have by' := boxCoordinates_in hr hy
  apply no i (p.comp e.symm.toContinuousLinearMap) (e x) bx _ (e y) by' _
    ⟨hin bx,(subgrad_pullback e Ω (F i) x p).mp px⟩ ⟨hin by',(subgrad_pullback e Ω (F i) y p).mp py⟩
  · change boxWidth r i*x i = _
    rw [left,mul_neg_one]
  · change boxWidth r i*y i = _
    rw [right,mul_one]

end AFEquality.Parabolic
