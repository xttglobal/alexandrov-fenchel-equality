/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.IndependentGapPagesFrame

/-! Independent oblique coordinates and oriented unit frames throughout
a neighborhood in the extreme set. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module RuledQuadric
open scoped Topology

structure IndependentRulingFrame (Ω : Set (Space 3)) (F : Fin 3 → Space 3 → ℝ)
    (σ : Equiv.Perm (Fin 3)) (x : Space 3) where
  basis : Basis (Fin 3) ℝ (Space 3)
  unit : ∀ j, ‖basis j‖=1
  flat : ∀ j, basis j∈gapFlatSpace Ω (F (σ j)) x

variable {Ω : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ} {σ : Equiv.Perm (Fin 3)} {x : Space 3}

def IndependentRulingFrame.ofIndependent (u : Fin 3 → Space 3) (ind : LinearIndependent ℝ u)
    (unit : ∀ j, ‖u j‖=1) (flat : ∀ j, u j∈gapFlatSpace Ω (F (σ j)) x) : IndependentRulingFrame Ω F σ x :=
  ⟨basisOfLinearIndependentOfCardEqFinrank ind (by simp),by simpa using unit,by simpa using flat⟩

@[simp] theorem IndependentRulingFrame.ofIndependent_apply (u : Fin 3 → Space 3) (ind : LinearIndependent ℝ u)
    (unit : ∀ j, ‖u j‖=1) (flat : ∀ j, u j∈gapFlatSpace Ω (F (σ j)) x) (j : Fin 3) :
    (IndependentRulingFrame.ofIndependent u ind unit flat).basis j=u j := by simp [ofIndependent]

def IndependentRulingFrame.facing (A : IndependentRulingFrame Ω F σ x) (y : Space 3) (j : Fin 3) :=
  gapFacing (gapFlatSpace Ω (F (σ j)) y) (A.basis j)

theorem IndependentRulingFrame.distinct {a R} (S : GapNullBall Ω F a R) (hx : x∈ball a R)
    (ex : extremeOn Ω F x) (A : IndependentRulingFrame Ω F σ x) {i j : Fin 3} (ne : i≠j) :
    gapFlatSpace Ω (F (σ i)) x≠gapFlatSpace Ω (F (σ j)) x := by
  intro eq
  rcases gap_unit_choices (S.flat_chord hx ex (σ j)).1 (A.unit i) (A.unit j) (eq ▸ A.flat i) (A.flat j) with e|e
  · exact ne (A.basis.injective e)
  · have b := congrArg (A.basis.coord i) e
    simp [Basis.coord_apply,Basis.repr_self_apply,ne.symm] at b

theorem IndependentRulingFrame.neighborhood {a R} (S : GapNullBall Ω F a R) (hx : x∈ball a R) (ex : extremeOn Ω F x)
    (A : IndependentRulingFrame Ω F σ x) :
    ∃ ρ>0, ∀ y∈ball x ρ, extremeOn Ω F y →
      LinearIndependent ℝ (A.facing y) ∧ ∀ j k, |A.basis.coord k (A.facing y j)-A.basis.coord k (A.basis j)|<1/4 := by
  let E := {z | extremeOn Ω F z}
  have lim (j : Fin 3) : Tendsto (fun y => A.facing y j) (𝓝[E] x) (𝓝 (A.basis j)) :=
    S.facing_tendsto hx ex (A.unit j) (A.flat j)
  have joint : Tendsto A.facing (𝓝[E] x) (𝓝 (⇑A.basis)) := tendsto_pi_nhds.mpr lim
  have ind : ∀ᶠ y in 𝓝[E] x, LinearIndependent ℝ (A.facing y) := joint (isOpen_setOf_linearIndependent.mem_nhds A.basis.linearIndependent)
  have close (j k : Fin 3) : ∀ᶠ y in 𝓝[E] x, |A.basis.coord k (A.facing y j)-A.basis.coord k (A.basis j)|<1/4 := by
    let c := A.basis.coord k
    have conv := ((c.continuous_of_finiteDimensional.tendsto _).comp (lim j)).sub_const (c (A.basis j))
    simpa [c] using conv.abs.eventually_lt_const (by norm_num : |c (A.basis j)-c (A.basis j)|<(1:ℝ)/4)
  obtain ⟨ρ,rp,near⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (ind.and
    (Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr (close j))))
  exact ⟨ρ,rp,fun _ h e => near h e⟩

end AFEquality.Parabolic

