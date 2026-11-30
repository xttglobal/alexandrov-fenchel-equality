/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SphericalMean
import AFEquality.AtomicSupport

/-! Positive finite atomic measures with a prescribed first moment and one
forbidden spherical atom. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {n : ℕ}

structure AvoidingMoment (z : Sphere n) (v : Space n) where
  measure : Measure (Sphere n)
  finite : IsFiniteMeasure measure
  support_finite : measure.support.Finite
  avoid : z ∉ measure.support
  moment : ∀ x : Space n, (∫ u : Sphere n, ⟪u.val,x⟫ ∂measure) = ⟪v,x⟫

private theorem moment_integrable (μ : Measure (Sphere n)) [IsFiniteMeasure μ] (x : Space n) :
    Integrable (fun u : Sphere n => ⟪u.val,x⟫) μ :=
  (continuous_subtype_val.inner continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def AvoidingMoment.add {z : Sphere n} {v w : Space n} (A : AvoidingMoment z v) (B : AvoidingMoment z w) :
    AvoidingMoment z (v+w) where
  measure := A.measure+B.measure
  finite := by letI := A.finite; letI := B.finite; infer_instance
  support_finite := by rw [Measure.support_add]; exact A.support_finite.union B.support_finite
  avoid := by rw [Measure.support_add]; exact fun h => h.elim A.avoid B.avoid
  moment x := by
    letI := A.finite
    letI := B.finite
    rw [integral_add_measure (moment_integrable _ _) (moment_integrable _ _),A.moment,B.moment,inner_add_left]

private def nonparallelMoment (z : Sphere n) (v : Space n) (outside : v ∉ ℝ ∙ z.val) :
    AvoidingMoment z v := by
  classical
  have ne : v ≠ 0 := fun h => outside (h ▸ Submodule.zero_mem _)
  let u := unitDirection v ne
  have repr : ‖v‖ • u.val = v := NormedSpace.norm_smul_normalize v
  have distinct : z ≠ u := by
    intro same
    apply outside
    rw [← repr]
    exact Submodule.smul_mem _ _ (same ▸ Submodule.mem_span_singleton_self z.val)
  let μ := weightedAtoms {u} (fun _ => ‖v‖)
  refine ⟨μ,inferInstance,(finite_singleton u).subset (fun w hw => Finset.mem_singleton.mp ((mem_support_weightedAtoms _ _ _).mp hw).1),
    fun h => distinct (Finset.mem_singleton.mp ((mem_support_weightedAtoms _ _ _).mp h).1),fun x => ?_⟩
  let g : C(Sphere n,ℝ) := ⟨fun t => ⟪t.val,x⟫,continuous_subtype_val.inner continuous_const⟩
  have id := weightedAtoms_integral {u} (fun _ => ‖v‖) (fun _ _ => norm_nonneg v) g
  change (∫ t, g t ∂μ) = _
  rw [id,Finset.sum_singleton]
  calc ⟪u.val,x⟫ * ‖v‖ = ⟪‖v‖ • u.val,x⟫ := by rw [real_inner_smul_left,mul_comm]
       _ = _ := congrArg (fun w => inner ℝ w x) repr

/-- Every first moment is realized by one or two positive atoms away from
the specified point in dimensions at least two. -/
def avoidingMoment (z : Sphere (n+2)) (v : Space (n+2)) : AvoidingMoment z v := by
  classical
  by_cases h : v ∈ ℝ ∙ z.val
  · have proper : (ℝ ∙ z.val : Submodule ℝ (Space (n+2))) ≠ ⊤ := by
      intro top
      have dim : Module.finrank ℝ (ℝ ∙ z.val) = 1 := finrank_span_singleton (fun eq => by
        have norm := mem_sphere_zero_iff_norm.mp z.property
        simp [eq] at norm)
      rw [top] at dim
      simp [Space] at dim
    have ex := SetLike.not_le_iff_exists.mp (show ¬ (⊤ : Submodule ℝ (Space (n+2))) ≤ ℝ ∙ z.val from fun le => proper (top_unique le))
    let w := ex.choose
    have hw : w ∉ ℝ ∙ z.val := ex.choose_spec.2
    let a := (2:ℝ)⁻¹ • v
    have ha : a ∈ ℝ ∙ z.val := Submodule.smul_mem _ _ h
    have p : a+w ∉ ℝ ∙ z.val := fun hi => hw ((Submodule.add_mem_iff_right _ ha).mp hi)
    have q : a-w ∉ ℝ ∙ z.val := by
      intro hi
      apply hw
      simpa using Submodule.sub_mem _ ha hi
    have e : (a+w)+(a-w) = v := by
      calc (a+w)+(a-w) = (2:ℝ) • a := by rw [two_smul]; abel
           _ = v := by simp [a,smul_smul]
    exact e ▸ (nonparallelMoment z (a+w) p).add (nonparallelMoment z (a-w) q)
  · exact nonparallelMoment z v h

/-- There is a positive finite centered spanning measure whose finite
support misses any chosen point. -/
theorem spanning_measure_avoiding (z : Sphere (n+2)) :
    ∃ μ : Measure (Sphere (n+2)), IsFiniteMeasure μ ∧ μ.support.Finite ∧ z ∉ μ.support ∧
      centeredSpherical μ ∧ spanningSpherical μ := by
  classical
  let v := fun i : Fin (n+2) => (EuclideanSpace.single i (1:ℝ) : Space (n+2))
  let A := fun i => avoidingMoment z (v i)
  let B := fun i => avoidingMoment z (-v i)
  let D := fun i => (A i).add (B i)
  let μ := ∑ i, (D i).measure
  haveI finiteD (i : Fin (n+2)) : IsFiniteMeasure (D i).measure := (D i).finite
  have cover (t : Finset (Fin (n+2))) :
      (∑ i ∈ t, (D i).measure).support.Finite ∧ z ∉ (∑ i ∈ t, (D i).measure).support := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      rw [Finset.sum_insert hi,Measure.support_add]
      exact ⟨(D i).support_finite.union ih.1,fun h => h.elim (D i).avoid ih.2⟩
  refine ⟨μ,inferInstance,(cover Finset.univ).1,(cover Finset.univ).2,fun x => ?_,?_⟩
  · rw [show μ = ∑ i, (D i).measure from rfl,integral_finsetSum_measure (fun i _ => moment_integrable _ x)]
    exact Finset.sum_eq_zero (fun i _ => by rw [(D i).moment]; simp)
  · apply Submodule.orthogonal_eq_bot_iff.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    ext i
    have le : (A i).measure ≤ μ := calc
      (A i).measure ≤ (D i).measure := Measure.le_add_right le_rfl
      _ ≤ μ := Finset.single_le_sum (f:=fun j => (D j).measure) (fun j _ => (D j).measure.zero_le) (Finset.mem_univ i)
    have ae : ∀ᵐ u : Sphere (n+2) ∂(A i).measure, ⟪u.val,x⟫ = 0 := Filter.mem_of_superset Measure.support_mem_ae
      (fun u hu => Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (mem_image_of_mem _
        (Measure.support_mono le hu))) hx)
    have eq := ((A i).moment x).symm.trans (integral_eq_zero_of_ae ae)
    simpa [v,EuclideanSpace.inner_single_left] using eq

end AFEquality.SubspaceProduct
