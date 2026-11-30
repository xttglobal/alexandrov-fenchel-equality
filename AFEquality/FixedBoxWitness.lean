/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BoxFlatTransport
import AFEquality.SeparatorWallAlternative
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A separator level in the parabolic box, for the fixed choice of
slopes used to exclude the ruled piece. -/

noncomputable section
namespace AFEquality.Parabolic

open Set Cubical Module MeasureTheory
local notation "X" => Fin 3 → ℝ
local notation "V" => Space 3 →L[ℝ] ℝ
local notation "V₀" => X →L[ℝ] ℝ

def BoxExtremeAt (Ω : Set (Space 3)) (F : Fin 3 → Space 3 → ℝ) (x : Space 3) : Prop :=
  ∀ I : Finset (Fin 3), I.Nonempty →
    finrank ℝ (Submodule.span ℝ (flatDirectionsOn Ω (∑ j ∈ I, F j) x))+I.card ≤ 3

/-- A two-dimensional common flat of the pair, a common normal direction of
both kink intervals, and the failure of the third entry to be affine on any
nontrivial line segment in that flat through the witness. -/
def BoxWallAt (Ω : Set (Space 3)) (F : Fin 3 → Space 3 → ℝ) (x : Space 3) : Prop :=
  ∃ (o : Fin 3) (N : V), N ≠ 0 ∧
    let I : Finset (Fin 3) := {o}ᶜ
    let A := flatDirectionsOn Ω (∑ j ∈ I, F j) x
    N.toLinearMap.ker = Submodule.span ℝ A ∧ finrank ℝ (Submodule.span ℝ A) = 2 ∧
    (∀ d ∈ A, d ∈ flatDirectionsOn Ω (F o) x → d=0) ∧
    ∀ j : Fin 2, ∃ p : V, ∃ h : ℝ, 0 < h ∧ subgradOn Ω (F (o.succAbove j)) x =
      (fun t : ℝ => p+t • N) '' Icc 0 h

private theorem outside_null_cube {A : Set X} (null : volume A = 0) :
    ∃ c : X, c ∉ A ∧ ∀ j, c j ∈ Ioo (0:ℝ) 1 := by
  let U := ⋂ j : Fin 3, (fun c : X => c j) ⁻¹' Ioo (0:ℝ) 1
  have pos : 0 < volume U := (isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage
    (continuous_apply j)).measure_pos volume ⟨fun _ => 1/2,mem_iInter.mpr (fun _ => by constructor <;> norm_num)⟩
  have ns : ¬ U ⊆ A := fun h => pos.ne' (measure_mono_null h null)
  obtain ⟨c,inside,outside⟩ := Set.not_subset.mp ns
  exact ⟨c,outside,mem_iInter.mp inside⟩

/-- The generic level is computed with the nominated three
separators. Any further null set of joint values can be avoided. -/
theorem selected_box_witness {Ω : Set (Space 3)} {r : ℝ} (hr : 0 < r)
    (ho : IsOpen Ω) (hin : parabolicBox r ⊆ Ω)
    (F : Fin 3 → Space 3 → ℝ) (cv : ∀ i, ConvexOn ℝ Ω (F i))
    (ξ : ∀ j, AssignedSeparator Ω (F j) r j (boxWidth r j))
    {A : Set X} (null : volume A = 0) :
    ∃ c : X, c ∉ A ∧ (∀ i, c i ∈ Ioo (0:ℝ) 1) ∧ ∃ x ∈ parabolicBox r,
      (∀ i, c i ∈ (ξ i).toFun '' subgradOn Ω (F i) x) ∧
      (BoxExtremeAt Ω F x ∨ BoxWallAt Ω F x) := by
  classical
  let e := boxCoordinates r hr
  let G := fun j => F j ∘ e
  let pull := boxSlope e
  let η : Fin 3 → C(V₀,ℝ) := fun j => (ξ j).toFun.comp ⟨pull,pull.continuous⟩
  have lip (j) : LocallyLipschitz (η j) := by
    obtain ⟨K,hK⟩ := (ξ j).lipschitz
    exact (hK.comp pull.lipschitz).locallyLipschitz
  have value (j) {y : X} (hy : y ∈ cube (Fin 3)) {p : V₀} (hp : p ∈ subgradOn (e ⁻¹' Ω) (G j) y) :
      (y j = -1 → η j p = 0) ∧ (y j = 1 → η j p = 1) := by
    have actual := (subgrad_pullback e Ω (F j) y p).mp hp
    constructor
    · intro h
      apply (ξ j).lower
      exact ⟨e y,⟨boxCoordinates_in hr hy,show boxWidth r j*y j = _ by rw [h,mul_neg_one]⟩,actual⟩
    · intro h
      apply (ξ j).upper
      exact ⟨e y,⟨boxCoordinates_in hr hy,show boxWidth r j*y j = _ by rw [h,mul_one]⟩,actual⟩
  obtain ⟨Z,z0,good⟩ := Separator.fixed_cube_wall_alternative (ho.preimage e.continuous)
    (fun y hy => hin (boxCoordinates_in hr hy)) G (fun j => (cv j).comp_linearMap e.toLinearEquiv.toLinearMap)
    η lip (fun _ _ hy h _ hp => (value _ hy hp).1 h) (fun _ _ hy h _ hp => (value _ hy hp).2 h)
  obtain ⟨c,out,range⟩ := outside_null_cube (measure_union_null z0 null)
  obtain ⟨⟨y,extreme⟩,inLevel,alt⟩ := good c (fun h => out (Or.inl h)) range
  have level := inLevel extreme
  refine ⟨c,fun h => out (Or.inr h),range,e y,boxCoordinates_in hr level.1,?_,?_⟩
  · intro i
    obtain ⟨p,hp,hc⟩ := level.2 i
    exact ⟨pull p,(subgrad_pullback e Ω (F i) y p).mp hp.2,hc⟩
  rcases alt y extreme with ex | ⟨o,N,nz,ker,no,segments⟩
  · left
    intro I ne
    rw [← box_flat_rank e Ω F I y]
    exact ex I ne
  · right
    have inj := (boxSlope_bijective e).injective
    refine ⟨o,pull N,fun z => nz (inj (z.trans pull.map_zero.symm)),?_,?_,?_,?_⟩
    · rw [← box_flat_span e Ω F {o}ᶜ y,← ker]
      ext z
      constructor
      · intro hz
        exact ⟨e.symm z,hz,e.apply_symm_apply z⟩
      · rintro ⟨w,hw,rfl⟩
        change N (e.symm (e w)) = 0
        rwa [e.symm_apply_apply]
    · rw [← box_flat_rank e Ω F {o}ᶜ y,← ker]
      have k := Module.Dual.finrank_ker_add_one_of_ne_zero
        (f:=N.toLinearMap) (fun h => nz (ContinuousLinearMap.coe_injective h))
      have dim : finrank ℝ X = 3 := by simp
      omega
    · intro d h1 h2
      obtain ⟨w,rfl⟩ := e.surjective d
      have comp : (∑ j ∈ ({o}ᶜ : Finset (Fin 3)), G j) = (∑ j ∈ ({o}ᶜ : Finset (Fin 3)), F j) ∘ e := by
        funext z; simp [G,Function.comp_def]
      have h1' := (flatDirections_pullback e Ω (∑ j ∈ ({o}ᶜ : Finset (Fin 3)), F j) y w).mpr h1
      rw [← comp] at h1'
      rw [no w h1' ((flatDirections_pullback e Ω (F o) y w).mpr h2),map_zero]
    · intro j
      obtain ⟨p,h,hp,seg⟩ := segments j
      refine ⟨pull p,h,hp,?_⟩
      rw [← boxSlope_subgradient e Ω (F (o.succAbove j)) y,seg,Set.image_image]
      simp [pull,Function.comp_def]

end AFEquality.Parabolic
