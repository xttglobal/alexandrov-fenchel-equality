/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ParabolicTilt
import AFEquality.OrderedFlatValues
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Two monotone probes and the slope of a ruling recover the full
subgradient on the doubly ruled graph x₃ = x₁x₂. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter MeasureTheory
open scoped Topology NNReal
abbrev RuledSlope := Space 3 →L[ℝ] ℝ

def probe (s : ℝ) := xyz 0 1 s
def ruling (t : ℝ) := xyz 1 0 t

private theorem grid_move_t (s t t' : ℝ) : gridPoint s t' - gridPoint s t = (t'-t) • probe s := by
  ext i
  fin_cases i <;> simp [gridPoint,probe,PiLp.sub_apply,PiLp.smul_apply] <;> ring

private theorem grid_move_s (s s' t : ℝ) : gridPoint s' t - gridPoint s t = (s'-s) • ruling t := by
  ext i
  fin_cases i <;> simp [gridPoint,ruling,PiLp.sub_apply,PiLp.smul_apply] <;> ring

theorem ordered_grid_probes {Ω : Set (Space 3)} {F : Space 3 → ℝ} {s t t' : ℝ}
    (lt : t<t') (h : gridPoint s t ∈ Ω) (h' : gridPoint s t' ∈ Ω) {p q : RuledSlope}
    (hp : p ∈ subgradOn Ω F (gridPoint s t)) (hq : q ∈ subgradOn Ω F (gridPoint s t')) : p (probe s) ≤ q (probe s) := by
  have a := hp _ h'
  have b := hq _ h
  rw [grid_move_t,map_smul,smul_eq_mul] at a b
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr lt)).mp
  nlinarith only [a,b]

def rulingSlope (F : Space 3 → ℝ) (L t : ℝ) := (F (gridPoint L t)-F (gridPoint (-L) t))/(2*L)

theorem ruling_slope_eq {Ω : Set (Space 3)} {F : Space 3 → ℝ} {L t : ℝ}
    (hL : 0<L) (left : gridPoint (-L) t ∈ Ω) (right : gridPoint L t ∈ Ω) {p : RuledSlope}
    (hp : p ∈ subgradOn Ω F (gridPoint (-L) t)) (hq : p ∈ subgradOn Ω F (gridPoint L t)) :
    p (ruling t) = rulingSlope F L t := by
  have a := hp _ right
  have b := hq _ left
  rw [grid_move_s,map_smul,smul_eq_mul] at a b
  apply (eq_div_iff (by positivity : 2*L ≠ 0)).mpr
  nlinarith only [a,b]

def reconstructSlope (L t a b c : ℝ) : RuledSlope :=
  let z := (b-a)/(2*L)
  (c-t*z) • (EuclideanSpace.projₗ (𝕜:=ℝ) (0 : Fin 3)).toContinuousLinearMap +
    ((a+b)/2) • (EuclideanSpace.projₗ (𝕜:=ℝ) (1 : Fin 3)).toContinuousLinearMap +
    z • (EuclideanSpace.projₗ (𝕜:=ℝ) (2 : Fin 3)).toContinuousLinearMap

/-- Inverting the three-probe system is polynomial in t and in the three
readings, for every fixed nonzero probe width. -/
theorem reconstruct_ruled_slope {L : ℝ} (hL : 0<L) (t : ℝ) (p : RuledSlope) :
    reconstructSlope L t (p (probe (-L))) (p (probe L)) (p (ruling t)) = p := by
  ext x
  have decomp : x = xyz (x 0) (x 1) (x 2) := by ext j; fin_cases j <;> simp
  have proj (i : Fin 3) : (EuclideanSpace.projₗ (𝕜:=ℝ) i) x = x i := rfl
  conv_rhs => rw [decomp]
  simp only [reconstructSlope,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,LinearMap.coe_toContinuousLinearMap',
    proj,probe,ruling,xyz,map_add,map_smul,smul_eq_mul]
  field_simp [hL.ne']
  ring

theorem grid_parameter_lipschitz (s : ℝ) : LipschitzWith ‖probe s‖₊ (gridPoint s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,grid_move_t,norm_smul,Real.dist_eq,Real.norm_eq_abs]
  exact le_of_eq (mul_comm ..)

/-- On a compact set of rulings, each convex entry has a normalized
ruling slope which becomes monotone after addition of a linear function. -/
theorem rulingSlope_monotone_after_linear {Ω : Set (Space 3)} (ho : IsOpen Ω) {J : Set ℝ} (compact : IsCompact J)
    {L : ℝ} (hL : 0<L) (ends : ∀ t ∈ J, gridPoint (-L) t ∈ Ω ∧ gridPoint L t ∈ Ω)
    (F : Space 3 → ℝ) (hf : ConvexOn ℝ Ω F) : ∃ D : ℝ, MonotoneOn (fun t => rulingSlope F L t+D*t) J := by
  have bound (s : ℝ) (inc : ∀ t ∈ J, gridPoint s t ∈ Ω) : ∃ C : ℝ≥0, LipschitzOnWith C (fun t => F (gridPoint s t)) J := by
    have map := grid_parameter_lipschitz s
    have cover : gridPoint s '' J ⊆ Ω := by rintro _ ⟨t,ht,rfl⟩; exact inc t ht
    obtain ⟨C,hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (compact.image map.continuous) ((hf.locallyLipschitzOn ho).mono cover)
    exact ⟨_,hC.comp map.lipschitzOnWith (fun t ht => mem_image_of_mem _ ht)⟩
  obtain ⟨A,ha⟩ := bound L (fun t ht => (ends t ht).2)
  obtain ⟨B,hb⟩ := bound (-L) (fun t ht => (ends t ht).1)
  refine ⟨((A:ℝ)+(B:ℝ))/(2*L),?_⟩
  intro s hs t ht st
  have plus := ha.dist_le_mul s hs t ht
  have minus := hb.dist_le_mul t ht s hs
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr st),neg_sub] at plus
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr st)] at minus
  have hp := (le_abs_self _).trans plus
  have hm := (le_abs_self _).trans minus
  dsimp only [rulingSlope]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,←add_div,div_le_div_iff_of_pos_right (by positivity : 0<2*L)]
  linarith

end AFEquality.Parabolic
