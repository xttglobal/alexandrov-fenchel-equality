/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallLeafFrame
import AFEquality.MixedHessianFlux
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-! Planar reduction of a measure-valued divergence-free tensor. -/

noncomputable section
namespace AFEquality.Extrusion.WallLeaf
open Set Filter MeasureTheory MixedChartWindow
open scoped Topology Manifold ContDiff

private theorem cutoff {n : ℕ} {K O : Set (Space n)} (hc : IsCompact K) (ho : IsOpen O) (inc : K ⊆ O) :
    ∃ f : Space n → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ O ∧
      (∀ᶠ x in 𝓝ˢ K, f x = 1) ∧ ∀ x, f x ∈ Icc 0 1 := by
  obtain ⟨L,hL,neigh,sub⟩ := exists_compact_between hc ho inc
  obtain ⟨f,oneNear,vanish,bound⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ, Space n)) (n:=⊤) hc.isClosed neigh
  have supp : tsupport (f : Space n → ℝ) ⊆ L :=
    closure_minimal (fun x hx => by by_contra out; exact hx (vanish x out)) hL.isClosed
  exact ⟨f,f.contMDiff.contDiff,hL.of_isClosed_subset (isClosed_tsupport _) supp,supp.trans sub,oneNear,bound⟩

private theorem measure_le_of_tests {n : ℕ} (μ ν : Measure (Space n)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {O : Set (Space n)} (ho : IsOpen O)
    (eq : ∀ f : Space n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ O →
      (∫ x, f x ∂μ) = ∫ x, f x ∂ν) {A : Set (Space n)} (ms : MeasurableSet A) (inc : A ⊆ O) :
    μ A ≤ ν A := by
  rw [ms.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top μ A),A.measure_eq_iInf_isOpen ν]
  refine iSup₂_le fun K hK => iSup_le fun hc => le_iInf₂ fun U hU => le_iInf fun op => ?_
  obtain ⟨f,hf,cs,supp,oneNear,bound⟩ := cutoff hc (ho.inter op) (subset_inter (hK.trans inc) (hK.trans hU))
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ K) (measure_ne_top ν U)).mp
  change μ.real K ≤ ν.real U
  rw [← integral_indicator_one hc.measurableSet,← integral_indicator_one op.measurableSet]
  have hμ := hf.continuous.integrable_of_hasCompactSupport (μ:=μ) cs
  have hν := hf.continuous.integrable_of_hasCompactSupport (μ:=ν) cs
  calc
    _ ≤ ∫ x, f x ∂μ := by
      apply integral_mono ((integrable_const (1:ℝ)).indicator hc.measurableSet) hμ
      intro x
      by_cases hx : x ∈ K
      · simp [hx,oneNear.self_of_nhdsSet x hx]
      · simpa [hx] using (bound x).1
    _ = ∫ x, f x ∂ν := eq f hf cs (supp.trans inter_subset_left)
    _ ≤ _ := by
      apply integral_mono hν ((integrable_const (1:ℝ)).indicator op.measurableSet)
      intro x
      by_cases hx : x ∈ U
      · simpa [hx] using (bound x).2
      · simp [hx,image_eq_zero_of_notMem_tsupport (fun h => hx (supp h).2)]

/-- Compactly supported smooth scalar tests determine a finite signed measure
on an open set. -/
theorem restrict_zero_of_tests {n : ℕ} (s : SignedMeasure (Space n)) {O : Set (Space n)} (ho : IsOpen O)
    (zero : ∀ f : Space n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ O →
      (∫ᵛ x, f x ∂•s) = 0) : s.restrict O = 0 := by
  let J := s.toJordanDecomposition
  have decomp : s = J.posPart.toSignedMeasure - J.negPart.toSignedMeasure :=
    s.toSignedMeasure_toJordanDecomposition.symm
  have eq (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) (cs : HasCompactSupport f) (inc : tsupport f ⊆ O) :
      (∫ x, f x ∂J.posPart) = ∫ x, f x ∂J.negPart := by
    have z := zero f hf cs inc
    have int (μ : Measure (Space n)) [IsFiniteMeasure μ] : μ.toSignedMeasure.Integrable f := by
      rw [VectorMeasure.Integrable,Measure.variation_toSignedMeasure]
      exact hf.continuous.integrable_of_hasCompactSupport cs
    have comm : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = ContinuousLinearMap.lsmul ℝ ℝ := by
      ext; exact mul_comm _ _
    have signed (μ : Measure (Space n)) [IsFiniteMeasure μ] : (∫ᵛ x, f x ∂•μ.toSignedMeasure) = ∫ x, f x ∂μ :=
      comm ▸ VectorMeasure.integral_toSignedMeasure
    rw [decomp,VectorMeasure.integral_sub_vectorMeasure (int _) (int _),signed,signed] at z
    exact sub_eq_zero.mp z
  ext A ms
  rw [VectorMeasure.restrict_apply _ ho.measurableSet ms,_root_.zero_apply,decomp,_root_.sub_apply,
    Measure.toSignedMeasure_apply_measurable (ms.inter ho.measurableSet),
    Measure.toSignedMeasure_apply_measurable (ms.inter ho.measurableSet),sub_eq_zero]
  exact congrArg ENNReal.toReal (le_antisymm (measure_le_of_tests _ _ ho eq (ms.inter ho.measurableSet) inter_subset_right)
    (measure_le_of_tests _ _ ho (fun f hf cs inc => (eq f hf cs inc).symm) (ms.inter ho.measurableSet) inter_subset_right))

private abbrev axis {n : ℕ} (j : Fin n) : Space n := EuclideanSpace.single j 1

/-- Project the spatial variable and both tangent arguments. -/
def planarBlock (T : Space 3 → Space 3 → SignedMeasure (Space 3)) (v w : Space 2) :=
  (T (plane v) (plane w)).map projection

private theorem measure_on_plane (μ : SignedMeasure (Space 3)) (carried : μ.restrict (range plane) = μ) :
    (μ.map projection).map plane = μ := by
  have ms := plane_embedding.isClosed_range.measurableSet
  have mp := projection.continuous_of_finiteDimensional.measurable
  have mi := plane_embedding.continuous.measurable
  ext A ha
  rw [VectorMeasure.map_apply _ mi ha,VectorMeasure.map_apply _ mp (mi ha)]
  have restr (B : Set (Space 3)) (hb : MeasurableSet B) : μ B = μ (B ∩ range plane) := by
    calc μ B = μ.restrict (range plane) B := congrArg (fun v : SignedMeasure (Space 3) => v B) carried.symm
         _ = _ := VectorMeasure.restrict_apply _ ms hb
  rw [restr _ (mp (mi ha)),restr A ha]
  congr 1
  ext x
  constructor <;> rintro ⟨hx,⟨y,rfl⟩⟩
  · exact ⟨by simpa only [mem_preimage,drop_insertZero] using hx,mem_range_self _⟩
  · exact ⟨by simpa only [mem_preimage,drop_insertZero] using hx,mem_range_self _⟩

private theorem transfer (μ : SignedMeasure (Space 3)) (carried : μ.restrict (range plane) = μ)
    (f : Space 3 → ℝ) : (∫ᵛ x, f x ∂•μ) = ∫ᵛ y, f (plane y) ∂•(μ.map projection) := by
  calc
    _ = ∫ᵛ x, f x ∂•((μ.map projection).map plane) := by rw [measure_on_plane μ carried]
    _ = _ := plane_embedding.integral_map_vectorMeasure

/-- Planar reduction, normal coefficients. The coordinate normal
multiplied by a scalar test has exactly one nonzero first derivative on
the plane. -/
theorem normal_zero {O : Set (Space 3)} (ho : IsOpen O) (T : Space 3 → Space 3 → SignedMeasure (Space 3))
    (carried : ∀ a b : Fin 3, (T (axis a) (axis b)).restrict (range plane) = T (axis a) (axis b))
    (div : ColumnDivergenceFree O T) (b : Fin 3) : (T normal (axis b)).restrict O = 0 := by
  apply restrict_zero_of_tests _ ho
  intro f hf cs inc
  let l := EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 0
  let g := fun x : Space 3 => l x * f x
  have hg : ContDiff ℝ 1 g := l.contDiff.mul (hf.of_le (by simp))
  have row := div g hg (HasCompactSupport.mul_left cs) (tsupport_mul_subset_right.trans inc) b
  have der (a : Fin 3) (y : Space 2) : fderiv ℝ g (plane y) (axis a) = if a=0 then f (plane y) else 0 := by
    have e := (l.hasFDerivAt.mul ((hf.differentiable (by simp)) (plane y)).hasFDerivAt).fderiv
    change fderiv ℝ ((fun x => l x) * f) _ _ = _
    rw [e]
    simp [l,plane,insertZero,axis,eq_comm]
  simp_rw [transfer _ (carried _ _) (fun x => fderiv ℝ g x _)] at row
  simp_rw [der] at row
  rw [Fin.sum_univ_succ] at row
  simpa [transfer _ (carried 0 b) f] using row

private theorem extend_test {O : Set (Space 3)} (ho : IsOpen O) (f : Space 2 → ℝ)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (inc : tsupport f ⊆ plane ⁻¹' O) :
    ∃ g : Space 3 → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ tsupport g ⊆ O ∧
      ∀ y, fderiv ℝ g (plane y) = (fderiv ℝ f y).comp projection.toContinuousLinearMap := by
  let K := plane '' tsupport f
  have comp : IsCompact K := hc.image plane_embedding.continuous
  obtain ⟨χ,hχ,cχ,sχ,near,_⟩ := cutoff comp ho (image_subset_iff.mpr inc)
  let g := fun x : Space 3 => χ x * f (projection x)
  refine ⟨g,(hχ.of_le (by simp)).mul (hf.comp projection.toContinuousLinearMap.contDiff),
    HasCompactSupport.mul_right cχ,tsupport_mul_subset_left.trans sχ,?_⟩
  intro y
  have germ : g =ᶠ[𝓝 (plane y)] (f ∘ projection) := by
    by_cases hy : y ∈ tsupport f
    · exact (eventually_nhdsSet_iff_forall.mp near _ (mem_image_of_mem plane hy)).mono (fun z hz => by simp [g,hz])
    · have H := (isClosed_tsupport f).isOpen_compl.mem_nhds hy
      have s : Tendsto projection (𝓝 (plane y)) (𝓝 y) := (drop_insertZero 0 y) ▸ projection.continuous_of_finiteDimensional.continuousAt
      filter_upwards [s H] with z hz
      simp [g,image_eq_zero_of_notMem_tsupport (show projection z ∉ tsupport f from hz)]
  rw [germ.fderiv_eq]
  have e := (((hf.differentiable (by decide)) (projection (plane y))).hasFDerivAt.comp (plane y) projection.toContinuousLinearMap.hasFDerivAt).fderiv
  rw [drop_insertZero] at e
  exact e

/-- Planar reduction, divergence of the tangent block, on the full preimage of the
open window. This also applies when the ambient open window is not a ball. -/
theorem planar_divergence {O : Set (Space 3)} (ho : IsOpen O) (T : Space 3 → Space 3 → SignedMeasure (Space 3))
    (carried : ∀ a b : Fin 3, (T (axis a) (axis b)).restrict (range plane) = T (axis a) (axis b))
    (div : ColumnDivergenceFree O T) : ColumnDivergenceFree (plane ⁻¹' O) (planarBlock T) := by
  intro f hf hc inc b
  obtain ⟨g,hg,cg,sg,der⟩ := extend_test ho f hf hc inc
  have row := div g hg cg sg b.succ
  have axes (a : Fin 2) : plane (axis a) = axis a.succ := by
    ext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [axis,plane,insertZero,Pi.single_apply]
  have proj0 : projection (axis 0) = 0 := by ext j; simp [axis,projection,dropCoordinate]
  have projS (a : Fin 2) : projection (axis a.succ) = axis a := by rw [← axes,drop_insertZero]
  change (∑ a : Fin 3, ∫ᵛ x, fderiv ℝ g x (axis a) ∂•(T (axis a) (axis b.succ))) = 0 at row
  simp_rw [transfer _ (carried _ _) (fun x => fderiv ℝ g x _),der] at row
  rw [Fin.sum_univ_succ] at row
  simpa only [planarBlock,axes,ContinuousLinearMap.comp_apply,LinearMap.coe_toContinuousLinearMap',
    proj0,map_zero,VectorMeasure.integral_zero,zero_add,projS] using row

end AFEquality.Extrusion.WallLeaf
