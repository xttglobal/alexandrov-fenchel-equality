/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ConjugateHessianDisintegrationHorizontal
import AFEquality.ConjugateHessianDisintegrationSource
import AFEquality.WallEdgeNormal

/-! Transport on Borel sets identifies the action on compactly supported tests. -/

noncomputable section
namespace AFEquality.ConjugateHessianDisintegration
open Set Filter MeasureTheory WallEdge NullExtremeInterior Extrusion
open scoped Topology ENNReal RealInnerProductSpace

theorem density_test {X : Type*} [MeasurableSpace X] {μ : Measure X} {k g : X → ℝ}
    (ig : Integrable k μ) (bg : BoundedBorel g) :
    (∫ᵛ x, g x ∂•(μ.withDensityᵥ k))=∫ x, g x*k x ∂μ := by
  let μp := μ.withDensity (fun x => ENNReal.ofReal (k x))
  let μn := μ.withDensity (fun x => ENNReal.ofReal (-k x))
  letI : IsFiniteMeasure μp := isFiniteMeasure_withDensity_ofReal ig.2
  letI : IsFiniteMeasure μn := isFiniteMeasure_withDensity_ofReal ig.neg.2
  have conv (ν : Measure X) [IsFiniteMeasure ν] : ν.toSignedMeasure.Integrable g := by
    rw [VectorMeasure.Integrable,Measure.variation_toSignedMeasure]
    exact bg.integrable ν
  rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part ig,
    VectorMeasure.integral_sub_vectorMeasure (conv μp) (conv μn),scalar_signed_integral,scalar_signed_integral]
  rw [integral_withDensity_eq_integral_toReal_smul₀ ig.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g,
    integral_withDensity_eq_integral_toReal_smul₀ (f:=fun x => ENNReal.ofReal (-k x)) ig.neg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g]
  simp only [ENNReal.toReal_ofReal',smul_eq_mul]
  have pb := ig.pos_part.mul_bdd bg.1.aestronglyMeasurable (ae_of_all _ bg.2.choose_spec)
  have nb := ig.neg_part.mul_bdd bg.1.aestronglyMeasurable (ae_of_all _ bg.2.choose_spec)
  rw [← integral_sub pb nb]
  apply integral_congr_ae (ae_of_all _ ?_)
  intro x
  rcases le_total (k x) 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring

theorem transport_test {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {β : Measure X}
    {k : X → ℝ} (ig : Integrable k β) {T : X → Z} (mT : Measurable T)
    {D : Set Z} (mD : MeasurableSet D) (H : SignedMeasure Z)
    (sets : ∀ A, MeasurableSet A → A ⊆ D → H A=∫ y in T ⁻¹' A, k y ∂β)
    {ζ : Z → ℝ} (bζ : BoundedBorel ζ) (support : ∀ x ∉ D, ζ x=0) :
    (∫ᵛ x, ζ x ∂•H) = ∫ y, ζ (T y)*k y ∂β := by
  let ν := (β.withDensityᵥ k).map T
  have re : H.restrict D = ν.restrict D := by
    ext A mA
    simp only [VectorMeasure.restrict_apply _ mD mA]
    unfold ν
    rw [sets _ (mA.inter mD) inter_subset_right,VectorMeasure.map_apply _ mT (mA.inter mD),
      withDensityᵥ_apply ig (mT (mA.inter mD))]
  have localize (m : SignedMeasure Z) : (∫ᵛ x in D, ζ x ∂•m)=∫ᵛ x, ζ x ∂•m :=
    VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero mD support
  let B : BoundedBorel (ζ ∘ T) := ⟨bζ.1.comp mT,bζ.2.choose,fun y => bζ.2.choose_spec _⟩
  have eq : (∫ᵛ x, ζ x ∂•H)=(∫ᵛ x, ζ x ∂•ν) := by
    rw [← localize H,← localize ν,re]
  rw [eq]
  haveI := variation_finite (β.withDensityᵥ k)
  rw [VectorMeasure.integral_map mT bζ.1.aestronglyMeasurable (B.integrable _)]
  exact density_test ig B

theorem labelMeasure_carried {K : Set (Space 2)} (W : MixedChartWindow 2) (j : Fin 3) (L R : Slice K)
    {Y : Set (Space 2)} (mY : MeasurableSet Y) {g : Space 2 → Space 2} (mg : Measurable g) :
    ∀ᵐ y ∂labelMeasure W j L R g (g ⁻¹' Y), y ∈ Y := by
  rw [ae_iff]
  change labelMeasure W j L R g (g ⁻¹' Y) Yᶜ = 0
  simp [labelMeasure,endpointTrace,Measure.map_apply mg mY.compl,Measure.restrict_apply (mg mY).compl,
    preimage_compl]

theorem localized_slice_test {K : Set (Space 2)} (F : ℝ → Slice K) (V W : MixedChartWindow 2) (i j : Fin 3)
    (w : Space 2 → Space 2) {Y : Set (Space 2)} (oY : IsOpen Y) (inK : Y ⊆ K)
    {a : ℝ} (ha : 0<a) (s : ℝ)
    (chart : ∀ h ∈ ({s,-a,a} : Set ℝ), ∀ y ∈ Y, y+h • w y ∈ K ∧
      subgradOn K (F 0).f y = subgradOn K (F h).f (y+h • w y))
    (sub : (F 0).point ⁻¹' Y ⊆ interior W.region)
    (f : V.Entry) {D : Set (Space 2)} (ms : MeasurableSet D)
    (pr : D ⊆ interior V.region) (ins : D ⊆ interior K)
    (hf : ∀ x ∈ D, f.val =ᶠ[𝓝 x] (F s).f)
    (reach : D ⊆ (fun y => y+s • w y) '' Y)
    (T : Space 2 → Space 2) (mT : Measurable T) (eq : ∀ y ∈ Y, T y=y+s • w y)
    (i₁ i₂ : Fin 2) {ζ : Space 2 → ℝ} (bζ : BoundedBorel ζ) (supp : ∀ x ∉ D, ζ x=0) :
    let g := (F 0).point
    let G := g ⁻¹' Y
    let β := labelMeasure W j (F (-a)) (F a) g G
    let L := endpointDensity W j (F (-a)) g G β
    let R := endpointDensity W j (F a) g G β
    (∫ᵛ x, ζ x ∂•(WallLeaf.planarHessian V i f i₁ i₂)) =
      ∫ y, ζ (T y)*PolarPair.cofactor (intercept (L y) (R y)+s • slope a (L y) (R y)) i₁ i₂ ∂β := by
  let g := (F 0).point
  let G := g ⁻¹' Y
  let β := labelMeasure W j (F (-a)) (F a) g G
  let L := endpointDensity W j (F (-a)) g G β
  let R := endpointDensity W j (F a) g G β
  let k (y : Space 2) := PolarPair.cofactor (intercept (L y) (R y)+s • slope a (L y) (R y)) i₁ i₂
  have ig (h : ℝ) (u v : Fin 2) : Integrable (fun y => endpointDensity W j (F h) g G β y u v) β :=
    SignedMeasure.integrable_rnDeriv _ _
  have ik : Integrable k β := by
    dsimp only [k]
    simp_rw [pencil_value ha]
    have both (i j : Fin 2) := ((ig (-a) i j).const_mul ((a-s)/(2*a))).add
      ((ig a i j).const_mul ((a+s)/(2*a)))
    fin_cases i₁ <;> fin_cases i₂
    · exact both 1 1
    · exact (both 1 0).neg
    · exact (both 0 1).neg
    · exact both 0 0
  apply transport_test ik mT ms _ _ bζ supp
  intro A mA aD
  have seteq : (fun y => y+s • w y) ⁻¹' A ∩ Y = T ⁻¹' A ∩ Y := by
    ext y
    by_cases hy : y ∈ Y
    · simp [hy,eq y hy]
    · simp [hy]
  have mt := (mT mA).inter oY.measurableSet
  have e := slice_transport F V W i j w oY inK ha s chart sub f mA (aD.trans pr) (aD.trans ins)
    (fun x hx => hf x (aD hx)) (aD.trans reach) (seteq ▸ mt) i₁ i₂
  rw [seteq] at e
  refine e.trans (setIntegral_congr_set ?_)
  filter_upwards [labelMeasure_carried W j (F (-a)) (F a) oY.measurableSet (F 0).continuous_point.measurable] with y hy
  exact propext ⟨And.left,fun h => ⟨h,hy⟩⟩

end AFEquality.ConjugateHessianDisintegration
