/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledQuadricProjective
import AFEquality.RuledQuadricArea
import AFEquality.LocalMixedMeasure

/-! Projective covariance of local mixed Monge–Ampère nullity for finite convex functions. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Extrusion MeasureTheory NormedSpace

/-- Insert the negative homogeneous coordinate on the selected gnomonic axis. -/
def axes (i : Fin 4) : Homogeneous ≃ₗ[ℝ] Space 4 where
  toFun p := insertZero i p.1 - p.2 • PiLp.single 2 i 1
  invFun v := (dropCoordinate i v, -v i)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · ext k
      simp [dropCoordinate,insertZero,Fin.succAbove_ne,PiLp.smul_apply]
    · simp [insertZero,PiLp.smul_apply]
  right_inv v := by
    ext j
    rcases eq_or_ne j i with rfl | h
    · simp [insertZero,PiLp.smul_apply]
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
      simp [insertZero,dropCoordinate,Fin.succAbove_ne,PiLp.smul_apply]
  map_add' p q := by simp [add_smul]; abel
  map_smul' a p := by simp [smul_sub,smul_smul]

@[simp] theorem axes_at (i : Fin 4) (x : Space 3) : axes i (x,1) = chartVector i x := by
  simp [axes,chartVector]

def normalMap (i : Fin 4) (M : Transformation) := (axes i).symm.trans (M.trans (axes i))

theorem normalMap_chartVector (i : Fin 4) (M : Transformation) {x : Space 3} (hx : x ∈ domain M) :
    normalMap i M (chartVector i x) = weight M x • chartVector i (chart M x) := by
  rw [← axes_at,← axes_at]
  change axes i (M ((axes i).symm (axes i _))) = _
  rw [LinearEquiv.symm_apply_apply,chart_homogeneous M (ne_of_gt hx),map_smul,smul_smul,
    mul_inv_cancel₀ (ne_of_gt hx),one_smul]

theorem chartFunction_dualBody (i : Fin 4) (M : Transformation) (B : Body 4)
    {x : Space 3} (hx : x ∈ domain M) :
    chartFunction i (dualBody (normalMap i M) B) x = perspective M (chartFunction i B) x := by
  rw [chartFunction,h_dualBody,normalMap_chartVector i M hx,h_smul_normal _ _ (le_of_lt hx)]
  rfl

theorem ray_gnomonic (i : Fin 4) (M : Transformation) {x : Space 3} (hx : x ∈ domain M) :
    ray (normalMap i M) (gnomonic i x) = gnomonic i (chart M x) := by
  apply Subtype.ext
  change NormedSpace.normalize (normalMap i M (‖chartVector i x‖⁻¹ • chartVector i x)) =
    NormedSpace.normalize (chartVector i (chart M x))
  rw [map_smul,normalize_smul_of_pos (chartVector_inv_pos i x),normalMap_chartVector i M hx,
    normalize_smul_of_pos (show 0 < weight M x from hx)]

theorem chart_bodies_null (i : Fin 4) (M : Transformation) (C : Fin 3 → Body 4)
    {U D : Set (Space 3)} (hu : IsOpen U) (hd : IsOpen D) (pos : U ⊆ domain M)
    (into : MapsTo (chart M) U D)
    (zero : mixedMongeAmpereMass univ D (fun j => chartFunction i (C j)) = 0) :
    mixedMongeAmpereMass univ U (fun j => chartFunction i (dualBody (normalMap i M) (C j))) = 0 := by
  apply (mixed_chart_null_iff i _ hu).mpr
  apply dualBody_area_null (normalMap i M) C ((isOpenMap_gnomonic i) U hu).measurableSet
  apply measure_mono_null _ ((mixed_chart_null_iff i C hd).mp zero)
  rintro w ⟨x,hx,e⟩
  refine ⟨chart M x,into hx,?_⟩
  rw [← ray_gnomonic i M (pos hx),e]
  exact ray_inverse (normalMap i M).symm w

/-- Nullity passes to any projective subchart whose image lies in a relatively
compact open part of the original convexity domain. The functions may be nonsmooth. -/
theorem perspective_null (M : Transformation) {Ω V D U : Set (Space 3)}
    (ho : IsOpen Ω) (hv : IsOpen V) (hd : IsOpen D) (hu : IsOpen U)
    (cv : Convex ℝ V) (compact : IsCompact (closure D)) (inc : closure D ⊆ Ω)
    (ne : D.Nonempty) (uv : U ⊆ V) (pos : V ⊆ domain M) (into : MapsTo (chart M) V Ω)
    (intoD : MapsTo (chart M) U D) (F : Fin 3 → Space 3 → ℝ) (hf : ∀ j, ConvexOn ℝ Ω (F j))
    (zero : mixedMongeAmpereMass Ω D F = 0) :
    mixedMongeAmpereMass V U (fun j => perspective M (F j)) = 0 := by
  let i : Fin 4 := 0
  choose C _ eq using fun j => exists_body_chart_eqOn i ho compact inc (hf j) (ne.mono subset_closure)
  have mass := mixedMass_eq_of_agree_near isOpen_univ ho hd (subset_univ _) (subset_closure.trans inc)
    (Subset.rfl : D ⊆ D) _ F (fun j => convexOn_chartFunction i (C j)) hf convex_univ (hf 0).1
    (fun j => (eq j).mono subset_closure)
  have pull := chart_bodies_null i M C hu hd (uv.trans pos) intoD (mass.trans zero)
  let B (j : Fin 3) := dualBody (normalMap i M) (C j)
  have rep (j) : EqOn (chartFunction i (B j)) (perspective M (F j)) U := by
    intro x hx
    rw [show chartFunction i (B j) x = _ from chartFunction_dualBody i M (C j) (pos (uv hx))]
    exact congrArg (weight M x * ·) (eq j (subset_closure (intoD hx)))
  exact (mixedMass_eq_of_agree_near isOpen_univ hv hu (subset_univ _) uv (Subset.rfl : U ⊆ U) _ _
    (fun j => convexOn_chartFunction i (B j)) (fun j => convexOn_perspective M cv pos into (hf j))
    convex_univ cv rep).symm.trans pull

end AFEquality.RuledQuadric

