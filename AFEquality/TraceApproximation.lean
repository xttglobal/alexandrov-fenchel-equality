/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.TraceNorm

/-! The last weak-limit step of the kernel claim for polytopal blocks.
Adjoining the test to the finite-dimensional trace space gives a uniform
obstruction whenever the test does not agree with any trace on the
limiting support. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace AFEquality
variable {n : ℕ}

/-- Either the specified test agrees with an element of the trace
space on the limiting support, or every sufficiently close measure
separates that test in squared integral from the entire trace space. -/
theorem trace_agreement_or_uniform_separation
    (D : Submodule ℝ C(Sphere n,ℝ)) [FiniteDimensional ℝ D] (μ : FiniteMeasure (Sphere n))
    (faithful : ∀ g : D, (∀ u ∈ (μ : Measure _).support, g.val u = 0) → g = 0)
    (f : C(Sphere n,ℝ)) :
    (∃ g : D, ∀ u ∈ (μ : Measure _).support, f u = g.val u) ∨
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ ν : FiniteMeasure (Sphere n) in 𝓝 μ,
        ∀ g : D, η ≤ ∫ u, (f u-g.val u)^2 ∂(ν : Measure _) := by
  classical
  by_cases existsTrace : ∃ g : D, ∀ u ∈ (μ : Measure _).support, f u = g.val u
  · exact Or.inl existsTrace
  right
  have outside : f ∉ D := fun hf => existsTrace ⟨⟨f,hf⟩,fun _ _ => rfl⟩
  let E := D ⊔ Submodule.span ℝ {f}
  haveI : FiniteDimensional ℝ E := by dsimp only [E]; infer_instance
  have full : ∀ v : E, (∀ u ∈ (μ : Measure _).support, v.val u = 0) → v = 0 := by
    intro v vanish
    obtain ⟨d,hd,b,hb,decomp⟩ := Submodule.mem_sup.mp v.property
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hb
    have eq (u) (hu : u ∈ (μ : Measure _).support) : d u + a*f u = 0 := by
      have h := vanish u hu
      rw [← decomp] at h
      exact h
    by_cases zero : a = 0
    · subst a
      have d0 := faithful ⟨d,hd⟩ (fun u hu => by simpa using eq u hu)
      have ed : d = 0 := congrArg Subtype.val d0
      apply Subtype.ext
      simpa [ed] using decomp.symm
    · apply (existsTrace ⟨⟨(-a⁻¹) • d,D.smul_mem _ hd⟩,?_⟩).elim
      intro u hu
      change f u = -a⁻¹*d u
      field_simp [zero]
      linarith [eq u hu]
  obtain ⟨c,hc,near⟩ := eventually_trace_norm_lower E μ full
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp D.closed_of_finiteDimensional.isOpen_compl f outside
  refine ⟨c*r^2,mul_pos hc (sq_pos_of_pos hr),?_⟩
  filter_upwards [near] with ν hν
  intro g
  have dist : r ≤ ‖f-g.val‖ := by
    by_contra! h
    exact hball (Metric.mem_ball.mpr (by simpa [dist_eq_norm,norm_sub_rev g.val f] using h)) g.property
  let v : E := ⟨f-g.val,E.sub_mem ((show Submodule.span ℝ {f} ≤ E from le_sup_right) (Submodule.mem_span_singleton_self f)) ((show D ≤ E from le_sup_left) g.property)⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le dist 2) hc.le).trans (hν v)

/-- Applies the dichotomy to varying approximating measures and traces.
No a priori bound on the chosen approximants is needed. -/
theorem exists_trace_of_weak_squared_error
    (D : Submodule ℝ C(Sphere n,ℝ)) [FiniteDimensional ℝ D] (μ : FiniteMeasure (Sphere n))
    (faithful : ∀ g : D, (∀ u ∈ (μ : Measure _).support, g.val u = 0) → g = 0)
    (f : C(Sphere n,ℝ)) (ν : ℕ → FiniteMeasure (Sphere n)) (g : ℕ → D)
    (weak : Tendsto ν atTop (𝓝 μ))
    (close : Tendsto (fun k => ∫ u, (f u-(g k).val u)^2 ∂(ν k : Measure _)) atTop (𝓝 0)) :
    ∃ r : D, ∀ u ∈ (μ : Measure _).support, f u = r.val u := by
  rcases trace_agreement_or_uniform_separation D μ faithful f with yes|⟨η,hη,near⟩
  · exact yes
  · obtain ⟨k,hk,hsmall⟩ := ((weak.eventually near).and (close.eventually_lt_const hη)).exists
    exact (hsmall.not_ge (hk (g k))).elim

end AFEquality
