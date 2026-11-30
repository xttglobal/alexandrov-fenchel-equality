/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChartAreaDomination
import AFEquality.DirectionalSegmentProjection
import AFEquality.SupercriticalProjectionPositivity
import AFEquality.SignedInequality

/-! Slicing a globally nonpositive signed area measure along the directions
of the distinguished reference yields null measures in each slice. -/

noncomputable section
namespace AFEquality
open Set Filter MeasureTheory FacetMatrix FacetMatrix.SimpleFacetChart
open scoped Topology Pointwise
variable {m n : ℕ}

private theorem segment_support_bound (H : Body n) (center : (0 : Space n) ∈ intrinsicInterior ℝ (H : Set _))
    (u : Space n) (hu : u ∈ (affineSpan ℝ (H : Set (Space n))).direction) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : Sphere n, sphereSupport (segmentBody 0 u) z ≤ c*sphereSupport H z := by
  have h0 : (0 : Space n) ∈ H := intrinsicInterior_subset center
  obtain ⟨o,ho,vo⟩ := mem_intrinsicInterior.mp center
  let S := affineSpan ℝ (H : Set (Space n))
  let path (t : ℝ) : S := ⟨t • u,by
    simpa using AffineSubspace.vadd_mem_of_mem_direction (S.direction.smul_mem t hu)
      (subset_affineSpan ℝ _ h0)⟩
  have p0 : path 0 = o := Subtype.ext (by simp [path,vo])
  have cont : Continuous path := (continuous_id.smul (continuous_const (y := u))).subtype_mk _
  have near := (cont.tendsto 0).eventually (isOpen_interior.mem_nhds (p0 ▸ ho))
  obtain ⟨t,ht,inside⟩ := (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)
    (near.filter_mono nhdsWithin_le_nhds)).exists
  have htmem : path t ∈ (Subtype.val ⁻¹' (H : Set (Space n)) : Set S) := interior_subset inside
  have sub : (segmentBody 0 u : Set (Space n)) ⊆ (t⁻¹ • H : Body n) := by
    apply (t⁻¹ • H : Body n).convex.segment_subset
    · exact ⟨0,h0,smul_zero _⟩
    · exact ⟨t • u,htmem,inv_smul_smul₀ ht.ne' u⟩
  refine ⟨_,inv_pos.mpr ht,fun z => ?_⟩
  change h (segmentBody 0 u) z.val ≤ t⁻¹*h H z.val
  rw [← h_smul (inv_pos.mpr ht).le]
  exact (support_le _ _).mpr fun y hy => le_support _ _ (sub hy)

private theorem dominated_integral_eq (μ ν : Measure (Sphere n)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (dom : μ ≤ ν) (f g : C(Sphere n, ℝ)) (c : ℝ) (nn : ∀ z, 0 ≤ g z)
    (upper : ∀ z, g z ≤ c*f z) (eq : ∫ z, f z ∂μ = ∫ z, f z ∂ν) :
    ∫ z, g z ∂μ = ∫ z, g z ∂ν := by
  have integr (M : Measure (Sphere n)) [IsFiniteMeasure M] (F : C(Sphere n,ℝ)) : Integrable F M :=
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply le_antisymm (integral_mono_measure dom (.of_forall nn) (integr ν g))
  have le := integral_mono_measure dom (.of_forall (fun z => sub_nonneg.mpr (upper z)))
    (((integr ν f).const_mul c).sub (integr ν g))
  change ∫ z, c*f z - g z ∂μ ≤ ∫ z, c*f z - g z ∂ν at le
  rw [integral_sub ((integr μ f).const_mul c) (integr μ g),integral_sub ((integr ν f).const_mul c) (integr ν g),
    integral_const_mul,integral_const_mul,eq] at le
  linarith only [le]

theorem projected_square_zero_of_nonpositive_area (H X Y : Body (m+3)) (D : Fin m → Body (m+3))
    (center : (0 : Space (m+3)) ∈ intrinsicInterior ℝ (H : Set _))
    (null : ∀ T, afVolume T X (Fin.cons H D) = afVolume T Y (Fin.cons H D))
    (dom : quadraticArea D X X + quadraticArea D Y Y ≤ quadraticArea D X Y + quadraticArea D X Y)
    (u : Sphere (m+3)) (hu : u.val ∈ (affineSpan ℝ (H : Set (Space (m+3)))).direction) :
    let π := linearImage (tangentCoordinates u)
    let E := fun j => π (D j)
    afVolume (π X) (π X) E - 2*afVolume (π X) (π Y) E + afVolume (π Y) (π Y) E = 0 := by
  let π := linearImage (tangentCoordinates u)
  let μ := quadraticArea D X X + quadraticArea D Y Y
  let ν := quadraticArea D X Y + quadraticArea D X Y
  let B := segmentBody 0 u.val
  let d := ((m+3:ℕ):ℝ)
  let V (T P Q : Body (m+3)) := afVolume T P (Fin.cons Q D)
  letI finite (P Q : Body (m+3)) : IsFiniteMeasure (quadraticArea D P Q) := (mixedAreaMeasure_represents _).1
  letI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  letI : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have sumFormula (T P Q R S : Body (m+3)) :
      ∫ z, sphereSupport T z ∂(quadraticArea D P Q+quadraticArea D R S) = d*(V T P Q+V T R S) := by
    have integr (M : Measure (Sphere (m+3))) [IsFiniteMeasure M] : Integrable (sphereSupport T) M :=
      (sphereSupport T).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add_measure (integr _) (integr _)]
    unfold quadraticArea
    rw [(mixedAreaMeasure_represents _).2 T,(mixedAreaMeasure_represents _).2 T]
    exact (mul_add _ _ _).symm
  have onH : ∫ z, sphereSupport H z ∂μ = ∫ z, sphereSupport H z ∂ν := by
    rw [sumFormula,sumFormula]
    dsimp only [V]
    rw [swap_first_third H X X,swap_first_third H Y Y,swap_first_third H X Y,
      null X,← null Y,afVolume_comm Y X]
  obtain ⟨c,_,upper⟩ := segment_support_bound H center u.val hu
  have nonneg (z : Sphere (m+3)) : 0 ≤ sphereSupport B z := by
    have mem : (0 : Space (m+3)) ∈ B := left_mem_segment ℝ _ _
    change 0 ≤ h B z.val
    simpa only [h,map_zero] using le_support B (innerSL ℝ z.val) mem
  have onB := dominated_integral_eq μ ν dom (sphereSupport H) (sphereSupport B) c nonneg upper onH
  rw [sumFormula,sumFormula,mul_add,mul_add] at onB
  have projected (P Q : Body (m+3)) :
      d*V B P Q = afVolume (π P) (π Q) (fun j => π (D j)) := by
    have v := mixedVolume_unitSegment u (Fin.cons P (Fin.cons Q D))
    exact v.trans (congrArg mixedVolume (funext fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j))
  rw [projected,projected,projected] at onB
  dsimp only
  linarith only [onB]

theorem projected_null_of_nonpositive_area (H X Y : Body (m+3)) (D : Fin m → Body (m+3))
    (center : (0 : Space (m+3)) ∈ intrinsicInterior ℝ (H : Set _))
    (sc : SupercriticalCollection (Fin.cons H D))
    (null : ∀ T, afVolume T X (Fin.cons H D) = afVolume T Y (Fin.cons H D))
    (dom : quadraticArea D X X + quadraticArea D Y Y ≤ quadraticArea D X Y + quadraticArea D X Y)
    (u : Sphere (m+3)) (hu : u.val ∈ (affineSpan ℝ (H : Set (Space (m+3)))).direction) :
    let π := linearImage (tangentCoordinates u)
    (mixedAreaMeasure (Fin.cons (π X) (fun j => π (D j)))).toMeasure =
      (mixedAreaMeasure (Fin.cons (π Y) (fun j => π (D j)))).toMeasure := by
  let π := linearImage (tangentCoordinates u)
  exact (primitive_signed_form_and_kernel _ (π X) (π Y) (π H) (sc.positive_projected_comparison u)
    (primitive_on_every_projection H X Y D null u)).2.mp
      (projected_square_zero_of_nonpositive_area H X Y D center null dom u hu)

end AFEquality
