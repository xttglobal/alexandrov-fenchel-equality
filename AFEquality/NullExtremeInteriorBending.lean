/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NullExtremeInteriorCoordinates
import AFEquality.LocalFlatDirections
import AFEquality.WallEdgeTrace

/-! A transversal convex partner bends on every interval of an original
chord. This uses the distributional second derivative and permits atoms or
singular continuous bending. -/

noncomputable section
namespace AFEquality.NullExtremeInterior
open Set MeasureTheory Metric
open scoped Topology ContDiff

/-- Distributional bending on an open interval. -/
def IsBendOn (g : ℝ → ℝ) (I : Set ℝ) (k : Measure ℝ) : Prop :=
  ∀ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ I →
    (∫ s, ζ s ∂k) = ∫ s, g s * deriv (deriv ζ) s

/-- A null interval for the bending makes a symmetric segment affine, hence
puts its direction in the original (domain-sensitive) flat. -/
theorem chord_bending_pos_of_extension {Ω : Set (Space 3)} {g : Space 3 → ℝ} (b d : Space 3)
    {I : Set ℝ} {k : Measure ℝ} (line : ∀ s ∈ I, b+s • d ∈ Ω)
    {u : ℝ → ℝ} (cg : Continuous u) (agree : ∀ s∈I, u s=g (b+s • d))
    (bend : IsBendOn (fun s => g (b+s • d)) I k)
    (transverse : ∀ s ∈ I, d ∉ flatDirectionsOn Ω g (b+s • d))
    {l r : ℝ} (lt : l < r) (incl : Ioo l r ⊆ I) : 0 < k (Ioo l r) := by
  by_contra! hn
  have zero := le_antisymm hn bot_le
  let t := (l+r)/2
  let δ := (r-l)/4
  have dp : 0 < δ := by dsimp [δ]; linarith
  have inside : Icc (t-δ) (t+δ) ⊆ Ioo l r := by
    intro s hs; dsimp [t,δ] at hs; constructor <;> linarith [hs.1,hs.2]
  have weak (ζ : ℝ → ℝ) (smooth : ContDiff ℝ ∞ ζ) (comp : HasCompactSupport ζ) (supp : tsupport ζ ⊆ Ioo l r) :
      (∫ s, u s * deriv (deriv ζ) s) = 0 := by
    have replace : (fun s => u s * deriv (deriv ζ) s) = fun s => g (b+s • d) * deriv (deriv ζ) s := by
      funext s
      by_cases hs : s∈I
      · rw [agree s hs]
      · have z : deriv (deriv ζ) s=0 := deriv_of_notMem_tsupport fun h => hs (incl (supp (tsupport_deriv_subset h)))
        simp [z]
    rw [replace,← bend ζ smooth comp (supp.trans incl),← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Ioo l r) (fun s hs => image_eq_zero_of_notMem_tsupport (fun h => hs (supp h)))]
    simp [Measure.restrict_eq_zero.mpr zero]
  have at_t : t ∈ Icc (t-δ) (t+δ) := ⟨by linarith,by linarith⟩
  have he := WallEdge.secant_of_weakSecondZero isOpen_Ioo cg weak inside at_t
  rw [agree _ (incl (inside at_t)),agree _ (incl (inside ⟨le_rfl,by linarith⟩)),
    agree _ (incl (inside ⟨by linarith,le_rfl⟩))] at he
  have low : b+(t-δ) • d ∈ Ω := line _ (incl (inside ⟨le_rfl,by linarith⟩))
  have high : b+(t+δ) • d ∈ Ω := line _ (incl (inside ⟨by linarith,le_rfl⟩))
  have aff : g (b+(t+δ) • d)+g (b+(t-δ) • d)=2*g (b+t • d) := by
    change ((t+δ)-(t-δ))*(g (b+t • d)-g (b+(t-δ) • d)) =
      (t-(t-δ))*(g (b+(t+δ) • d)-g (b+(t-δ) • d)) at he
    exact (mul_left_cancel₀ dp.ne' (by linarith only [he] :
      δ*(g (b+(t+δ) • d)+g (b+(t-δ) • d))=δ*(2*g (b+t • d))))
  apply transverse t (incl (inside at_t))
  refine ⟨δ,dp,?_,?_,?_⟩
  · simpa only [add_smul,add_assoc] using high
  · simpa only [sub_smul,add_sub_assoc] using low
  · simpa only [add_smul,sub_smul,add_assoc,add_sub_assoc] using aff

theorem chord_bending_pos {Ω : Set (Space 3)} {g : Space 3 → ℝ} (b d : Space 3)
    {I : Set ℝ} {k : Measure ℝ} (line : ∀ s ∈ I, b+s • d ∈ Ω)
    (cg : Continuous (fun s : ℝ => g (b+s • d))) (bend : IsBendOn (fun s => g (b+s • d)) I k)
    (transverse : ∀ s ∈ I, d ∉ flatDirectionsOn Ω g (b+s • d))
    {l r : ℝ} (lt : l < r) (incl : Ioo l r ⊆ I) : 0 < k (Ioo l r) :=
  chord_bending_pos_of_extension b d line cg (fun _ _ => rfl) bend transverse lt incl

end AFEquality.NullExtremeInterior
