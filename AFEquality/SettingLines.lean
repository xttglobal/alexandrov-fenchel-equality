/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.QuadraticChartSupport
import AFEquality.MinimalContactFace

/-! The flat line of an entry at a null extreme point in dimension three.
Its full intersection with the chart ball is a common contact chord, lies
in the comparison support, and has the same intrinsic flat at every point. -/

noncomputable section
namespace AFEquality.Extrusion
open Set Metric MeasureTheory Module Parabolic Filter
open scoped Topology

private theorem flat_space_on_chord {n : ℕ} {f : Space n → ℝ} (hf : ConvexOn ℝ univ f)
    (p : Space n →L[ℝ] ℝ) (hp : p ∈ subgradOn univ f 0)
    (T : Submodule ℝ (Space n)) (eq : (T : Set _) = symmetricFlatDirections f 0)
    {r : ℝ} (chord : ∀ y ∈ T, y ∈ ball 0 r → y ∈ contactSet univ f p)
    {y : Space n} (hy : y ∈ T) (inside : y ∈ ball 0 r) :
    symmetricFlatDirections f y = T := by
  let C := contactSet univ f p
  have cv : Convex ℝ C := convex_contactSet hf p
  have base : (0 : Space n) ∈ C := ⟨trivial,hp⟩
  have atY : y ∈ C := chord y hy inside
  have g0 : (lineGerms C cv 0 base : Set (Space n)) = (T : Set (Space n)) := by
    rw [eq,← flatDirectionsOn_univ,flatDirectionsOn_eq_lineGerms hf (mem_univ _) hp]
  rw [← flatDirectionsOn_univ,flatDirectionsOn_eq_lineGerms hf (mem_univ _) atY.2]
  apply Set.Subset.antisymm
  · have mem : y ∈ flatFace C cv 0 base := ⟨atY,by change y-0 ∈ (lineGerms C cv 0 base : Set _); rwa [g0,sub_zero]⟩
    intro d hd
    have h : d ∈ (lineGerms C cv 0 base : Set (Space n)) := lineGerms_le_of_mem_flatFace cv base mem hd
    rwa [g0] at h
  · intro d hd
    have near : ∀ᶠ t : ℝ in 𝓝 0, y+t • d ∈ ball 0 r := by
      have c : Continuous (fun t : ℝ => y+t • d) := by fun_prop
      apply (c.tendsto 0) (isOpen_ball.mem_nhds (by simpa using inside))
    filter_upwards [near] with t ht
    exact chord _ (T.add_mem hy (T.smul_mem t hd)) ht

theorem null_extreme_flat_chord (i : Fin 4) (K : Body 4) (C : Fin 2 → Body 4)
    {r : ℝ} (hr : 0 < r)
    (ext : gnomonic i 0 ∈ extremeDirections (Fin.cons K C))
    (zero : (mixedAreaMeasure (Fin.cons K C)).toMeasure (gnomonic i '' ball 0 r)=0) :
    ∃ T : Submodule ℝ (Space 3), finrank ℝ T=1 ∧
      ∀ y ∈ T, y ∈ ball 0 r →
        gnomonic i y ∈ (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support ∧
        subgradOn univ (chartFunction i K) 0 ⊆ subgradOn univ (chartFunction i K) y ∧
        symmetricFlatDirections (chartFunction i K) y = T := by
  let f := chartFunction i K
  let T := Submodule.span ℝ (symmetricFlatDirections f 0)
  have out : gnomonic i 0 ∉ (mixedAreaMeasure (Fin.cons K C)).toMeasure.support := fun h =>
    ((Measure.mem_support_iff_forall _).mp h _ (((isOpenMap_gnomonic i) _ isOpen_ball).mem_nhds
      (mem_image_of_mem _ (mem_ball_self hr)))).ne' zero
  have two := rank_two_of_extreme_outside _ _ ext out 0
  change finrank ℝ (Submodule.span ℝ (touchingCone K (‖chartVector i 0‖⁻¹ • chartVector i 0)))=2 at two
  rw [span_touchingCone_pos_scale _ _ (chartVector_inv_pos i 0)] at two
  have rank := chart_flat_finrank i K 0
  rw [two] at rank
  have dim : finrank ℝ T=1 := Nat.succ.inj rank
  have center := mem_ball_support_of_tail C (gnomonic i 0)
    (extreme_is_subtuple (Fin.cons K C) (Fin.succEmb _) ext) (ball_support_four C)
  have cf := convexOn_chartFunction i K
  obtain ⟨p,hp⟩ := subgradOn_nonempty isOpen_univ cf (mem_univ (0 : Space 3))
  have eq : (T : Set _) = symmetricFlatDirections f 0 := by
    dsimp only [T]
    rw [← flatDirectionsOn_univ,flatDirectionsOn_eq_lineGerms cf (mem_univ _) hp,Submodule.span_eq]
  have along (y : Space 3) (hy : y ∈ T) (inside : y ∈ ball 0 r) {p : Space 3 →L[ℝ] ℝ}
      (hp : p ∈ subgradOn univ f 0) :
      gnomonic i y ∈ (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support ∧
      y ∈ contactSet univ f p := by
    by_cases z : y=0
    · subst y; exact ⟨center,trivial,hp⟩
    let v : Sphere 3 := ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr z)])⟩
    have nz : v.val ≠ 0 := fun h => by simpa [h] using mem_sphere_zero_iff_norm.mp v.property
    have line : (ℝ ∙ v.val) = T := Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem ..).mpr (T.smul_mem _ hy)) (by rw [dim,finrank_span_singleton nz])
    have hit := mixed_support_along_flat_ray i K C v (line ▸ Submodule.subset_span) hr zero center hp
      ‖y‖ ⟨norm_nonneg _,mem_ball_zero_iff.mp inside⟩
    have ident : ‖y‖ • v.val = y := by
      change ‖y‖ • (‖y‖⁻¹ • y)=y
      rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr z),one_smul]
    rwa [ident] at hit
  exact ⟨T,dim,fun y hy inside => ⟨(along y hy inside hp).1,fun _ h => (along y hy inside h).2.2,
    flat_space_on_chord cf p hp T eq (fun z hz inside => (along z hz inside hp).2) hy inside⟩⟩

end AFEquality.Extrusion
