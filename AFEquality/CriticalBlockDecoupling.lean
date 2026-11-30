/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BlockPresentationIntegrals
import AFEquality.IntrinsicBlockRigidity

/-! Separating different maximal critical subspaces on the common
complementary support, via dominated intrinsic area tests. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory Filter
open scoped RealInnerProductSpace NNReal
variable {k n : ℕ}

private theorem span_linear_from_tests (hn : 0 < n) (μ : Measure (Sphere (n+1))) [IsFiniteMeasure μ]
    (center : centeredSpherical μ) (span : spanningSpherical μ) (f : C(Sphere (n+1),ℝ))
    (test : ∀ P : Body (n+1), (0 : Space (n+1)) ∈ interior (P : Set _) →
      (mixedAreaMeasure (fun _ : Fin n => P)).toMeasure ≤ (2:ℝ≥0) • μ →
      (∫ w, f w ∂(mixedAreaMeasure (fun _ : Fin n => P)))=0) :
    ∃ v, ∀ w ∈ μ.support, f w=⟪w.val,v⟫ := by
  cases n with
  | zero => omega
  | succ n => exact linear_on_support_of_dominated_diagonal μ center span f test

/-- If the sum of balanced block terms and a linear form vanishes on a
test body's area support, every term whose complementary pairing is
positive is itself linear on the support of its intrinsic block measure. -/
theorem decouple_critical_blocks (C : Fin k → Body (k+2)) (hc : CriticalCollection C) (X : Body (k+2))
    (W : Finset (BlockIndex C)) (t : Space (k+2)) (g : (J : BlockIndex C) → BalancedBlock J)
    (joint : ∀ u ∈ (mixedAreaMeasure (Fin.cons X C)).toMeasure.support, ⟪u.val,t⟫+∑ J ∈ W, (g J).eval u.val=0)
    (I : BlockIndex C) (inW : I ∈ W)
    (pos : let π := orthogonalBody (collectionSpan C I.val)ᗮ (critical_complement_dimension C I.val I.property.2.1)
      0 < mixedVolume (Fin.cons (π X) (π ∘ C ∘ I.valᶜ.orderEmbOfFin rfl))) :
    ∃ v : Space (I.val.card+1), ∀ z ∈ (mixedAreaMeasure I.references).toMeasure.support,
      sphereSupport (g I).P z - sphereSupport (g I).Q z=⟪z.val,v⟫ := by
  classical
  let κ := (mixedAreaMeasure I.references).toMeasure
  let f := sphereSupport (g I).P - sphereSupport (g I).Q
  apply span_linear_from_tests (Finset.card_pos.mpr I.property.1) κ (mixedArea_centered I.references)
    (critical_block_nondegeneracy C I.val hc I.property.2.1).2 f
  intro P _ bound
  let G := replaceCriticalBlock C I.val I.property.2.1 P
  let ν := (mixedAreaMeasure (Fin.cons X G)).toMeasure
  have incl : ν.support ⊆ (mixedAreaMeasure (Fin.cons X C)).toMeasure.support :=
    replace_area_support_subset C hc I.val I.property.2.1 P X 2 bound
  have integrable (J : BlockIndex C) : Integrable (fun u : Sphere (k+2) => (g J).eval u.val) ν :=
    ((sphereSupport (J.embed (g J).P)).continuous.sub (sphereSupport (J.embed (g J).Q)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have primitive : ∀ᵐ u : Sphere (k+2) ∂ν, ⟪u.val,t⟫+∑ J ∈ W, (g J).eval u.val = 0 :=
    Filter.mem_of_superset Measure.support_mem_ae (fun u hu => joint u (incl hu))
  have all := integral_eq_zero_of_ae primitive
  have it : Integrable (fun u : Sphere (k+2) => ⟪u.val,t⟫) ν :=
    (continuous_subtype_val.inner continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add it (integrable_finsetSum _ fun J _ => integrable J),
    integral_finsetSum _ (fun J _ => integrable J),mixedArea_centered (Fin.cons X G) t,zero_add] at all
  have other (J : BlockIndex C) (_ : J ∈ W) (ne : J ≠ I) :
      (∫ u : Sphere (k+2), (g J).eval u.val ∂ν)=0 := by
    have sep := maximalCriticalSets_disjoint hc J.property I.property (fun eq => ne (Subtype.ext eq))
    exact unchanged_block_integral_zero C J (g J) G X (fun j hj =>
      if_neg (fun hi => Finset.disjoint_left.mp sep hj hi))
  rw [Finset.sum_eq_single I other (fun miss => (miss inW).elim)] at all
  exact repeated_block_intrinsic_mean_zero C I (g I) P X pos all

/-- The complementary test can be chosen as the sum of the bodies in a
different maximal critical block, with no extra positivity hypothesis. -/
theorem decouple_on_maximal_block (C : Fin k → Body (k+2)) (hc : CriticalCollection C) (G : BlockIndex C)
    (W : Finset (BlockIndex C)) (t : Space (k+2)) (g : (J : BlockIndex C) → BalancedBlock J)
    (joint : ∀ u ∈ (mixedAreaMeasure (Fin.cons (∑ j ∈ G.val, C j) C)).toMeasure.support,
      ⟪u.val,t⟫+∑ J ∈ W, (g J).eval u.val=0)
    (I : BlockIndex C) (inW : I ∈ W) (ne : I ≠ G) :
    ∃ v : Space (I.val.card+1), ∀ z ∈ (mixedAreaMeasure I.references).toMeasure.support,
      sphereSupport (g I).P z - sphereSupport (g I).Q z=⟪z.val,v⟫ :=
  decouple_critical_blocks C hc _ W t g joint I inW
    (other_maximal_block_positive C hc I.val G.val I.property G.property (fun e => ne (Subtype.ext e)))

end AFEquality.SubspaceProduct
