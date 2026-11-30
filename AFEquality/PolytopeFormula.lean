/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Approximation
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace AFEquality

open Set MeasureTheory
open scoped Pointwise Topology RealInnerProductSpace

variable {m : ℕ}

theorem IsPolytope.add {K L : Body m} (hK : IsPolytope K) (hL : IsPolytope L) :
    IsPolytope (K+L) := by
  obtain ⟨V,hV,hK⟩ := hK
  obtain ⟨W,hW,hL⟩ := hL
  refine ⟨V+W, hV.add hW, ?_⟩
  rw [ConvexBody.coe_add, hK, hL, convexHull_add]

theorem IsPolytope.smul {K : Body m} (hK : IsPolytope K) (t : ℝ) :
    IsPolytope (t • K) := by
  obtain ⟨V,hV,hK⟩ := hK
  refine ⟨t • V, hV.smul_set, ?_⟩
  change t • (K : Set (Space m)) = _
  rw [hK, convexHull_smul]

theorem isExposed_exposedFace (K : Body m) (u : Space m) :
    IsExposed ℝ (K : Set (Space m)) (exposedFace K u) := by
  intro _
  refine ⟨innerSL ℝ u, ?_⟩
  ext x
  change (x ∈ K ∧ (innerSL ℝ u) x = support K (innerSL ℝ u)) ↔
    x ∈ K ∧ ∀ y ∈ K, (innerSL ℝ u) y ≤ (innerSL ℝ u) x
  constructor
  · rintro ⟨hx, he⟩
    exact ⟨hx, fun y hy ↦ he ▸ le_support K _ hy⟩
  · rintro ⟨hx, he⟩
    exact ⟨hx, le_antisymm (le_support _ _ hx) ((support_le _ _).mpr he)⟩

/-- The face exposed by a normal is the convex hull of precisely those
generators on its supporting hyperplane. -/
theorem exposedFace_eq_convexHull_generators {K : Body m} {V : Set (Space m)}
    (hV : V.Finite) (hK : (K : Set (Space m)) = convexHull ℝ V) (u : Space m) :
    exposedFace K u = convexHull ℝ (V ∩ exposedFace K u) := by
  let F := exposedFace K u
  have he := isExposed_exposedFace K u
  have hf : IsCompact F := he.isCompact K.isCompact
  have hv : Convex ℝ F := he.convex K.convex
  have sub : F.extremePoints ℝ ⊆ V ∩ F := by
    intro x hx
    have h := he.isExtreme.extremePoints_subset_extremePoints hx
    rw [hK] at h
    exact ⟨extremePoints_convexHull_subset h, hx.1⟩
  change F = convexHull ℝ (V ∩ F)
  apply Subset.antisymm
  · conv_lhs => rw [← closure_convexHull_extremePoints hf hv]
    exact closure_minimal (convexHull_mono sub)
      ((hV.subset inter_subset_left).isCompact_convexHull ℝ).isClosed
  · exact convexHull_min inter_subset_right hv

/-- A polytope has only finitely many distinct exposed faces, including
all facets and all their lower-dimensional subfaces. -/
theorem finite_exposedFaces {K : Body m} (hK : IsPolytope K) :
    (Set.range (exposedFace K)).Finite := by
  obtain ⟨V, hV, hK⟩ := hK
  refine (hV.powerset.image (convexHull ℝ)).subset ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨V ∩ exposedFace K u, inter_subset_left, (exposedFace_eq_convexHull_generators hV hK u).symm⟩

/-- Every boundary point of a body with interior maximizes a nonzero normal. -/
theorem exists_normal_of_mem_frontier {K : Body m} (hI : (interior (K : Set (Space m))).Nonempty)
    {x : Space m} (hx : x ∈ frontier (K : Set (Space m))) :
    ∃ u : Space m, u ≠ 0 ∧ x ∈ exposedFace K u := by
  obtain ⟨f, hf, hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point K.convex hx.2 hI
  let u := (InnerProductSpace.toDual ℝ (Space m)).symm f
  have huf (y : Space m) : (innerSL ℝ u) y = f y := by
    simpa only [innerSL_apply_apply, u] using
      (InnerProductSpace.toDual_symm_apply (x := y) (y := f))
  have hne : u ≠ 0 := by
    intro h
    apply hf
    ext y
    rw [← huf, h]
    simp
  have hxK : x ∈ K := K.isCompact.isClosed.closure_subset_iff.mpr Subset.rfl hx.1
  refine ⟨u, hne, hxK, le_antisymm (le_support K (innerSL ℝ u) hxK) ?_⟩
  apply (support_le K _).mpr
  intro y hy
  change (innerSL ℝ u) y ≤ (innerSL ℝ u) x
  simpa only [huf] using hmax y hy

/-- Every nonzero point of a convex body containing the origin in its interior
lies on a radial segment from the origin to a proper exposed face. -/
theorem exists_radial_exposedFace {K : Body m} (h₀ : (0 : Space m) ∈ interior (K : Set (Space m)))
    {x : Space m} (hx : x ∈ K) (hx₀ : x ≠ 0) :
    ∃ (u y : Space m) (t : ℝ), u ≠ 0 ∧ y ∈ exposedFace K u ∧
      t ∈ Ioc (0 : ℝ) 1 ∧ x = t • y := by
  let t := gauge (K : Set (Space m)) x
  have hN := mem_interior_iff_mem_nhds.mp h₀
  have ht : 0 < t :=
    (gauge_pos (absorbent_nhds_zero hN) (K.isCompact.isVonNBounded ℝ)).mpr hx₀
  have hfront : t⁻¹ • x ∈ frontier (K : Set (Space m)) := by
    apply (gauge_eq_one_iff_mem_frontier K.convex hN).mp
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr ht.le), smul_eq_mul]
    exact inv_mul_cancel₀ ht.ne'
  obtain ⟨u,hu,hy⟩ := exists_normal_of_mem_frontier ⟨0,h₀⟩ hfront
  exact ⟨u, t⁻¹ • x, t, hu, hy, ⟨ht, gauge_le_one_of_mem hx⟩,
    by simp [smul_smul, ht.ne']⟩

/-- The unit-height normalization of a supporting linear form is legitimate
whenever the origin is interior and its normal is nonzero. -/
theorem support_pos_of_zero_mem_interior {K : Body m}
    (h₀ : (0 : Space m) ∈ interior (K : Set (Space m))) {u : Space m} (hu : u ≠ 0) :
    0 < h K u := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h₀)
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let a := ε / (2 * ‖u‖)
  have ha : 0 < a := div_pos hε (by positivity)
  have hau : ‖a • u‖ = ε/2 := by
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    dsimp [a]
    field_simp
  have hx : a • u ∈ K := hb (Metric.mem_ball.mpr (by
    rw [dist_zero_right, hau]
    linarith))
  have hsup := le_support K (innerSL ℝ u) hx
  change ⟪u, a • u⟫ ≤ h K u at hsup
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hsup
  exact (mul_pos ha (sq_pos_of_pos hnu)).trans_le hsup

/-- The radial cone cut off at a base face. -/
def facePyramid (F : Set (Space m)) : Set (Space m) :=
  (fun q : ℝ × Space m ↦ q.1 • q.2) '' (Icc 0 1 ×ˢ F)

theorem isCompact_facePyramid {F : Set (Space m)} (hF : IsCompact F) :
    IsCompact (facePyramid F) :=
  (isCompact_Icc.prod hF).image (by fun_prop)

private def normalForm (K : Body m) (u : Space m) : Space m →ₗ[ℝ] ℝ :=
  (h K u)⁻¹ • (innerSL ℝ u).toLinearMap

private theorem normalForm_le {K : Body m} {u x : Space m}
    (hu : 0 < h K u) (hx : x ∈ K) : normalForm K u x ≤ 1 := by
  have hx' := le_support K (innerSL ℝ u) hx
  change (innerSL ℝ u) x ≤ h K u at hx'
  change (h K u)⁻¹ * (innerSL ℝ u) x ≤ 1
  simpa [hu.ne'] using mul_le_mul_of_nonneg_left hx' (inv_nonneg.mpr hu.le)

private theorem exposedFace_iff_normalForm {K : Body m} {u x : Space m} (hu : 0 < h K u) :
    x ∈ exposedFace K u ↔ x ∈ K ∧ normalForm K u x = 1 := by
  change (x ∈ K ∧ (innerSL ℝ u) x = h K u) ↔
    x ∈ K ∧ (h K u)⁻¹ * (innerSL ℝ u) x = 1
  rw [inv_mul_eq_div, div_eq_one_iff_eq hu.ne']

/-- Distinct supporting faces have radial cones with volume-null overlap.
Their common rays lie in the kernel of the difference of the two supporting
forms normalized to equal one on their respective faces. -/
theorem aeDisjoint_facePyramids {K : Body m} {u v : Space m}
    (hu : 0 < h K u) (hv : 0 < h K v) (hne : exposedFace K u ≠ exposedFace K v) :
    AEDisjoint volume (facePyramid (exposedFace K u)) (facePyramid (exposedFace K v)) := by
  let f := normalForm K u - normalForm K v
  have hf : f ≠ 0 := by
    intro he
    have eqv : normalForm K u = normalForm K v := sub_eq_zero.mp he
    apply hne
    ext x
    rw [exposedFace_iff_normalForm hu, exposedFace_iff_normalForm hv, eqv]
  apply measure_mono_null (t := (LinearMap.ker f : Set (Space m))) _ (Measure.addHaar_submodule
    volume _ (fun h ↦ hf (LinearMap.ker_eq_top.mp h)))
  rintro x ⟨⟨⟨t,a⟩, ⟨ht, ha⟩, htx⟩, ⟨⟨s,b⟩, ⟨hs,hb⟩, hsx⟩⟩
  change t • a = x at htx
  change s • b = x at hsx
  have hua : normalForm K u a = 1 := ((exposedFace_iff_normalForm hu).mp ha).2
  have hvb : normalForm K v b = 1 := ((exposedFace_iff_normalForm hv).mp hb).2
  have hux : normalForm K u x = t := by rw [← htx, map_smul, hua, smul_eq_mul, mul_one]
  have hvx : normalForm K v x = s := by rw [← hsx, map_smul, hvb, smul_eq_mul, mul_one]
  have hts : t ≤ s := by
    rw [← hux, ← hsx, map_smul, smul_eq_mul]
    exact mul_le_of_le_one_right hs.1 (normalForm_le hu hb.1)
  have hst : s ≤ t := by
    rw [← hvx, ← htx, map_smul, smul_eq_mul]
    exact mul_le_of_le_one_right ht.1 (normalForm_le hv ha.1)
  change normalForm K u x - normalForm K v x = 0
  rw [hux, hvx, le_antisymm hts hst, sub_self]

/-- All distinct faces exposed by nonzero normals, with the repeated
descriptions of a single face identified. -/
def polytopeFaces (K : Body m) (hK : IsPolytope K) : Finset (Set (Space m)) :=
  ((finite_exposedFaces hK).subset
    (show {F | ∃ u : Space m, u ≠ 0 ∧ F = exposedFace K u} ⊆ range (exposedFace K) from
      fun _ ⟨u, _, hu⟩ ↦ ⟨u,hu.symm⟩)).toFinset

theorem mem_polytopeFaces {K : Body m} {hK : IsPolytope K} {F : Set (Space m)} :
    F ∈ polytopeFaces K hK ↔ ∃ u : Space m, u ≠ 0 ∧ F = exposedFace K u :=
  Set.Finite.mem_toFinset _

/-- A polytope containing the origin in its interior is the union of the
pyramids joining the origin to its supporting faces. -/
theorem polytope_eq_union_facePyramids {K : Body (m+1)} (hK : IsPolytope K)
    (h₀ : (0 : Space (m+1)) ∈ interior (K : Set (Space (m+1)))) :
    (K : Set (Space (m+1))) = ⋃ F ∈ polytopeFaces K hK, facePyramid F := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro hx
    by_cases hz : x = 0
    · subst x
      obtain ⟨u,hu⟩ := exists_ne (0 : Space (m+1))
      obtain ⟨y,hy⟩ := exposedFace_nonempty K u
      exact ⟨exposedFace K u, mem_polytopeFaces.mpr ⟨u,hu,rfl⟩,
        (0,y), ⟨⟨le_rfl, zero_le_one⟩,hy⟩, zero_smul _ _⟩
    · obtain ⟨u,y,t,hu,hy,ht,he⟩ := exists_radial_exposedFace h₀ hx hz
      exact ⟨exposedFace K u, mem_polytopeFaces.mpr ⟨u,hu,rfl⟩,
        (t,y), ⟨⟨ht.1.le,ht.2⟩,hy⟩,he.symm⟩
  · rintro ⟨F, hF, ⟨t,y⟩, ⟨ht,hy⟩, rfl⟩
    obtain ⟨u,_,rfl⟩ := mem_polytopeFaces.mp hF
    simpa using K.convex (interior_subset h₀) hy.1 (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)

/-- Ordinary volume is the sum of the volumes of the supporting-face pyramids.
The faces may share boundaries. Their pyramids are pairwise disjoint almost
everywhere, including the contributions of faces of lower dimension. -/
theorem bodyVolume_eq_sum_facePyramids {K : Body (m+1)} (hK : IsPolytope K)
    (h₀ : (0 : Space (m+1)) ∈ interior (K : Set (Space (m+1)))) :
    bodyVolume K = ∑ F ∈ polytopeFaces K hK, volume.real (facePyramid F) := by
  have hc (F) (hF : F ∈ polytopeFaces K hK) : IsCompact (facePyramid F) := by
    obtain ⟨u, _, rfl⟩ := mem_polytopeFaces.mp hF
    exact isCompact_facePyramid ((isExposed_exposedFace K u).isCompact K.isCompact)
  unfold bodyVolume
  rw [polytope_eq_union_facePyramids hK h₀]
  apply measureReal_biUnion_finset₀
  · intro F hF G hG hne
    obtain ⟨u,hu,rfl⟩ := mem_polytopeFaces.mp hF
    obtain ⟨v,hv,rfl⟩ := mem_polytopeFaces.mp hG
    exact aeDisjoint_facePyramids (support_pos_of_zero_mem_interior h₀ hu)
      (support_pos_of_zero_mem_interior h₀ hv) hne
  · exact fun F hF ↦ (hc F hF).measurableSet.nullMeasurableSet
  · exact fun F hF ↦ (hc F hF).measure_lt_top.ne

/-- In normal and tangential coordinates, the horizontal section of the
pyramid over a base at height H is a dilate of the base by t / H. -/
def normalPyramid (H : ℝ) (B : Set (Space m)) : Set (ℝ × Space m) :=
  {q | q.1 ∈ Icc 0 H ∧ q.2 ∈ (q.1 / H) • B}

theorem isCompact_normalPyramid {B : Set (Space m)} (hB : IsCompact B) (H : ℝ) :
    IsCompact (normalPyramid H B) := by
  let p := fun q : ℝ × Space m ↦ (q.1, (q.1 / H) • q.2)
  have he : normalPyramid H B = p '' (Icc 0 H ×ˢ B) := by
    ext q
    constructor
    · rintro ⟨ht, b, hb, he⟩
      exact ⟨(q.1, b), ⟨ht, hb⟩, Prod.ext rfl he⟩
    · rintro ⟨⟨t,b⟩, ⟨ht,hb⟩, rfl⟩
      exact ⟨ht,b,hb,rfl⟩
  rw [he]
  exact (isCompact_Icc.prod hB).image (by dsimp [p]; fun_prop)

/-- For a convex nonempty base, the section construction is the ordinary
convex hull of the apex and the base in its supporting hyperplane. -/
theorem normalPyramid_eq_convexHull {H : ℝ} (hH : 0 < H) {B : Set (Space m)}
    (hv : Convex ℝ B) (hne : B.Nonempty) :
    normalPyramid H B = convexHull ℝ (insert (0 : ℝ × Space m) ({H} ×ˢ B)) := by
  rw [convexHull_insert ((singleton_nonempty H).prod hne),
    ((convex_singleton H).prod hv).convexHull_eq]
  ext q
  rw [mem_convexJoin]
  constructor
  · rintro ⟨ht, b, hb, he⟩
    refine ⟨0, rfl, (H, b), ⟨rfl, hb⟩, 1 - q.1/H, q.1/H,
      sub_nonneg.mpr ((div_le_one hH).mpr ht.2), div_nonneg ht.1 hH.le, by ring, ?_⟩
    rw [smul_zero, zero_add]
    exact Prod.ext (div_mul_cancel₀ _ hH.ne') he
  · rintro ⟨_, rfl, ⟨t,b⟩, ⟨ht,hb⟩, a, c, ha, hc, hac, rfl⟩
    have ht' : t = H := ht
    subst t
    simp only [smul_zero, zero_add]
    change c * H ∈ Icc 0 H ∧ _ ∈ (c * H / H) • B
    rw [mul_div_cancel_right₀ _ hH.ne']
    exact ⟨⟨mul_nonneg hc hH.le, by nlinarith⟩, b, hb, rfl⟩

/-- Volume of a single facet pyramid. This also applies to compact bases of
zero m-dimensional volume. -/
theorem volume_normalPyramid {H : ℝ} (hH : 0 < H) {B : Set (Space m)} (hB : IsCompact B) :
    volume.real (normalPyramid H B) = H * volume.real B / (m + 1 : ℝ) := by
  classical
  let T := normalPyramid H B
  have hc : IsCompact T := isCompact_normalPyramid hB H
  have hi : Integrable (T.indicator (1 : ℝ × Space m → ℝ)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, integrable_indicator_iff hc.measurableSet]
    exact integrableOn_const hc.measure_lt_top.ne
  have per (t : ℝ) :
      (∫ x : Space m, T.indicator (1 : ℝ × Space m → ℝ) (t,x)) =
        (Icc 0 H).indicator (fun r : ℝ ↦ (r/H)^m * volume.real B) t := by
    by_cases ht : t ∈ Icc 0 H
    · rw [indicator_of_mem ht]
      have he : (fun x : Space m ↦ T.indicator (1 : ℝ × Space m → ℝ) (t,x)) =
          ((t/H) • B).indicator (1 : Space m → ℝ) := by
        ext x
        simp [T, normalPyramid, indicator, ht.1, ht.2]
      rw [he, integral_indicator_one (hB.smul (t/H)).measurableSet, measureReal_def,
        Measure.addHaar_smul_of_nonneg _ (div_nonneg ht.1 hH.le),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (div_nonneg ht.1 hH.le) _)]
      simp [measureReal_def, finrank_euclideanSpace]
    · have hn : ¬ (0 ≤ t ∧ t ≤ H) := ht
      simp [T, normalPyramid, indicator, hn]
  change volume.real T = _
  rw [← integral_indicator_one hc.measurableSet, Measure.volume_eq_prod,
    integral_prod _ hi]
  simp_rw [per]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hH.le, intervalIntegral.integral_mul_const]
  simp_rw [div_pow]
  rw [intervalIntegral.integral_div, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, pow_succ]
  field_simp [hH.ne']

private def rotateNormal (u : Sphere (m+1)) : Space (m+1) ≃ₗᵢ[ℝ] Space (m+1) :=
  Submodule.reflection (ℝ ∙ (u.val - EuclideanSpace.single 0 (1 : ℝ)))ᗮ

private theorem rotateNormal_self (u : Sphere (m+1)) :
    rotateNormal u u.val = EuclideanSpace.single 0 (1 : ℝ) := by
  apply Submodule.reflection_sub
  simp

private def normalCoordinates (u : Sphere (m+1)) : Space (m+1) →ₗ[ℝ] (ℝ × Space m) where
  toFun x := ((rotateNormal u x) 0, WithLp.toLp 2 (fun j ↦ (rotateNormal u x) ((0 : Fin (m+1)).succAbove j)))
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

private theorem normalCoordinates_fst (u : Sphere (m+1)) (x : Space (m+1)) :
    (normalCoordinates u x).1 = ⟪u.val,x⟫ := by
  rw [← (rotateNormal u).inner_map_map u.val x, rotateNormal_self, EuclideanSpace.inner_single_left]
  simp [normalCoordinates]

private theorem normalCoordinates_volume (u : Sphere (m+1)) (T : Set (Space (m+1))) :
    volume (normalCoordinates u '' T) = volume T := by
  let e₁ := (rotateNormal u).toHomeomorph.toMeasurableEquiv
  let e₂ := (MeasurableEquiv.toLp 2 (Fin (m+1) → ℝ)).symm
  let e₃ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) ↦ ℝ) 0
  let e₄ := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ))
  let e := ((e₁.trans e₂).trans e₃).trans e₄
  have hp₄ : MeasurePreserving e₄ volume volume := by
    exact (MeasurePreserving.id (μ := (volume : Measure ℝ))).prod (PiLp.volume_preserving_toLp (Fin m))
  have hp : MeasurePreserving e volume volume :=
    hp₄.comp ((volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) 0).comp
      ((PiLp.volume_preserving_ofLp (Fin (m+1))).comp (rotateNormal u).measurePreserving))
  change volume (e '' T) = _
  rw [MeasurableEquiv.image_eq_preimage_symm]
  exact hp.symm.measure_preimage_equiv T

/-- The m-dimensional Euclidean volume of the exposed face in an orthonormal
tangential chart. It vanishes on exposed faces of dimension less than m. -/
def exposedFaceArea (K : Body (m+1)) (u : Sphere (m+1)) : ℝ :=
  volume.real ((fun x ↦ (normalCoordinates u x).2) '' exposedFace K u)

private def tangentCoordinates (u : Sphere (m+1)) : Space (m+1) →ₗ[ℝ] Space m :=
  (LinearMap.snd ℝ ℝ (Space m)).comp (normalCoordinates u)

/-- The exposed face, translated into its orthogonal tangential coordinates,
is an ordinary convex body in dimension m. -/
def projectedFace (K : Body (m+1)) (u : Sphere (m+1)) : Body m :=
  let F := exposedFace K u.val
  let A := tangentCoordinates u
  let he := isExposed_exposedFace K u.val
  ⟨A '' F, (he.convex K.convex).linear_image A,
    (he.isCompact K.isCompact).image A.continuous_of_finiteDimensional,
    (exposedFace_nonempty K u.val).image _⟩

theorem projectedFace_isPolytope {K : Body (m+1)} (hK : IsPolytope K) (u : Sphere (m+1)) :
    IsPolytope (projectedFace K u) := by
  obtain ⟨V,hV,hK⟩ := hK
  refine ⟨tangentCoordinates u '' (V ∩ exposedFace K u.val),
    (hV.subset inter_subset_left).image _, ?_⟩
  change tangentCoordinates u '' exposedFace K u.val = _
  conv_lhs => rw [exposedFace_eq_convexHull_generators hV hK u.val]
  exact (tangentCoordinates u).image_convexHull _

theorem exposedFace_add (K L : Body m) (u : Space m) :
    exposedFace (K+L) u = exposedFace K u + exposedFace L u := by
  ext x
  constructor
  · rintro ⟨⟨a,ha,b,hb,rfl⟩, he⟩
    rw [inner_add_right, h_add] at he
    have hak : ⟪u,a⟫ ≤ h K u := le_support K (innerSL ℝ u) ha
    have hbl : ⟪u,b⟫ ≤ h L u := le_support L (innerSL ℝ u) hb
    exact ⟨a,⟨ha,by linarith⟩,b,⟨hb,by linarith⟩,rfl⟩
  · rintro ⟨a,⟨ha,he⟩,b,⟨hb,hf⟩,rfl⟩
    exact ⟨⟨a,ha,b,hb,rfl⟩, by rw [inner_add_right, he, hf, h_add]⟩

private theorem add_mem_exposedFace_iff {K L : Body m} {x y : Space m}
    (hx : x ∈ K) (hy : y ∈ L) (u : Space m) :
    x+y ∈ exposedFace (K+L) u ↔ x ∈ exposedFace K u ∧ y ∈ exposedFace L u := by
  constructor
  · intro hxy
    have he := hxy.2
    rw [inner_add_right, h_add] at he
    have hk : ⟪u,x⟫ ≤ h K u := le_support K (innerSL ℝ u) hx
    have hl : ⟪u,y⟫ ≤ h L u := le_support L (innerSL ℝ u) hy
    exact ⟨⟨hx,by linarith⟩,⟨hy,by linarith⟩⟩
  · rintro ⟨hku,hlu⟩
    rw [exposedFace_add]
    exact Set.add_mem_add hku hlu

/-- Minkowski addition takes the common refinement of the normal fans.
This equality also holds for lower-dimensional summands. -/
theorem faceNormalCone_add (K L : Body m) (u : Space m) :
    faceNormalCone (K+L) u = faceNormalCone K u ∩ faceNormalCone L u := by
  ext v
  change (exposedFace (K+L) u ⊆ exposedFace (K+L) v) ↔
    (exposedFace K u ⊆ exposedFace K v) ∧ (exposedFace L u ⊆ exposedFace L v)
  constructor
  · intro hsum
    obtain ⟨a,ha⟩ := exposedFace_nonempty K u
    obtain ⟨b,hb⟩ := exposedFace_nonempty L u
    constructor
    · intro x hx
      exact ((add_mem_exposedFace_iff hx.1 hb.1 v).mp
        (hsum ((add_mem_exposedFace_iff hx.1 hb.1 u).mpr ⟨hx,hb⟩))).1
    · intro y hy
      exact ((add_mem_exposedFace_iff ha.1 hy.1 v).mp
        (hsum ((add_mem_exposedFace_iff ha.1 hy.1 u).mpr ⟨ha,hy⟩))).2
  · rintro ⟨hK,hL⟩
    rw [exposedFace_add, exposedFace_add]
    exact Set.add_subset_add hK hL

theorem exposedFace_smul_body (K : Body m) (u : Space m) {c : ℝ} (hc : 0 < c) :
    exposedFace (c • K) u = c • exposedFace K u := by
  ext x
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,he⟩
    rw [h_smul hc.le, real_inner_smul_right, mul_right_inj' hc.ne'] at he
    exact ⟨y,⟨hy,he⟩,rfl⟩
  · rintro ⟨y,⟨hy,he⟩,rfl⟩
    exact ⟨Set.smul_mem_smul_set hy, by rw [h_smul hc.le, real_inner_smul_right, he]⟩

theorem projectedFace_add (K L : Body (m+1)) (u : Sphere (m+1)) :
    projectedFace (K+L) u = projectedFace K u + projectedFace L u := by
  apply SetLike.coe_injective
  change tangentCoordinates u '' exposedFace (K+L) u.val =
    tangentCoordinates u '' exposedFace K u.val + tangentCoordinates u '' exposedFace L u.val
  rw [exposedFace_add, Set.image_add]

theorem projectedFace_smul (K : Body (m+1)) (u : Sphere (m+1)) {c : ℝ} (hc : 0 < c) :
    projectedFace (c • K) u = c • projectedFace K u := by
  apply SetLike.coe_injective
  change tangentCoordinates u '' exposedFace (c • K) u.val = c • (tangentCoordinates u '' exposedFace K u.val)
  rw [exposedFace_smul_body K u.val hc]
  ext x
  constructor
  · rintro ⟨_, ⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_, ⟨y,hy,rfl⟩, (map_smul _ _ _).symm⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨c • y, smul_mem_smul_set hy, map_smul _ _ _⟩

private theorem exposedFace_add_eq_iff (K L : Body m) (u v : Space m) :
    exposedFace (K+L) u = exposedFace (K+L) v ↔
      exposedFace K u = exposedFace K v ∧ exposedFace L u = exposedFace L v := by
  have inc (a b : Space m) :
      exposedFace (K+L) a ⊆ exposedFace (K+L) b ↔
        (exposedFace K a ⊆ exposedFace K b) ∧ (exposedFace L a ⊆ exposedFace L b) :=
    Set.ext_iff.mp (faceNormalCone_add K L a) b
  constructor
  · intro he
    obtain ⟨ha,hb⟩ := (inc u v).mp he.subset
    obtain ⟨ha',hb'⟩ := (inc v u).mp he.symm.subset
    exact ⟨ha.antisymm ha', hb.antisymm hb'⟩
  · rintro ⟨hK,hL⟩
    rw [exposedFace_add, exposedFace_add, hK, hL]

/-- The equivalence relation on directions defining the exposed faces of
K+tL is independent of t throughout the positive ray. -/
theorem exposedFace_pencil_eq_iff (K L : Body m) (u v : Space m) {t : ℝ} (ht : 0 < t) :
    exposedFace (K+t • L) u = exposedFace (K+t • L) v ↔
      exposedFace (K+L) u = exposedFace (K+L) v := by
  rw [exposedFace_add_eq_iff, exposedFace_add_eq_iff, exposedFace_smul_body L u ht,
    exposedFace_smul_body L v ht]
  congr! 1
  constructor
  · intro he
    have hs := congrArg (fun S : Set (Space m) ↦ t⁻¹ • S) he
    simpa only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] using hs
  · exact congrArg (fun S : Set (Space m) ↦ t • S)

theorem projectedFace_volume (K : Body (m+1)) (u : Sphere (m+1)) :
    bodyVolume (projectedFace K u) = exposedFaceArea K u := rfl

/-- Only full-dimensional bases in the supporting hyperplane contribute.
Thus lower-dimensional exposed faces in the finite sum carry zero mass. -/
theorem exposedFaceArea_eq_zero_of_finrank_lt (K : Body (m+1)) (u : Sphere (m+1))
    (hd : Module.finrank ℝ (affineSpan ℝ (exposedFace K u.val)).direction < m) :
    exposedFaceArea K u = 0 := by
  let L := tangentCoordinates u
  let S := affineSpan ℝ (exposedFace K u.val)
  let T := S.map L.toAffineMap
  have hne : T ≠ ⊤ := by
    intro he
    have hdim : Module.finrank ℝ T.direction ≤ Module.finrank ℝ S.direction := by
      change Module.finrank ℝ (S.map L.toAffineMap).direction ≤ _
      rw [AffineSubspace.map_direction]
      exact Submodule.finrank_map_le _ _
    rw [he, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace] at hdim
    exact (not_le_of_gt (show Module.finrank ℝ S.direction < m from hd))
      (by simpa only [Fintype.card_fin] using hdim)
  have hsub : L '' exposedFace K u.val ⊆ (T : Set (Space m)) :=
    image_mono (subset_affineSpan ℝ _)
  change (volume (L '' exposedFace K u.val)).toReal = 0
  rw [measure_mono_null hsub (Measure.addHaar_affineSubspace volume T hne), ENNReal.toReal_zero]

/-- Each exposed face contributes its support number times its tangential
volume, divided by the ambient dimension, to the pyramid dissection. -/
theorem volume_facePyramid_eq_support_mul_area (K : Body (m+1)) (u : Sphere (m+1))
    (hu : 0 < h K u.val) :
    volume.real (facePyramid (exposedFace K u.val)) =
      h K u.val * exposedFaceArea K u / (m+1 : ℝ) := by
  let H := h K u.val
  let F := exposedFace K u.val
  let A := normalCoordinates u
  let B := (fun x ↦ (A x).2) '' F
  have hc : IsCompact B := ((isExposed_exposedFace K u.val).isCompact K.isCompact).image
    (continuous_snd.comp A.continuous_of_finiteDimensional)
  have hxF (x) (hx : x ∈ F) : (A x).1 = H := (normalCoordinates_fst _ x).trans hx.2
  have he : A '' (facePyramid F) = normalPyramid H B := by
    ext q
    constructor
    · rintro ⟨_, ⟨⟨t,x⟩, ⟨ht,hx⟩, rfl⟩, rfl⟩
      change (A (t • x)).1 ∈ Icc 0 H ∧ (A (t • x)).2 ∈ ((A (t • x)).1 / H) • B
      rw [map_smul]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hxF x hx]
      exact ⟨⟨mul_nonneg ht.1 hu.le, mul_le_of_le_one_left hu.le ht.2⟩, (A x).2, ⟨x,hx,rfl⟩,
        congrArg (fun r : ℝ ↦ r • (A x).2) (mul_div_cancel_right₀ t hu.ne')⟩
    · rintro ⟨ht, _, ⟨x,hx,rfl⟩, he⟩
      have ht' : q.1/H ∈ Icc 0 1 := ⟨div_nonneg ht.1 hu.le, (div_le_one hu).mpr ht.2⟩
      refine ⟨(q.1/H) • x, ⟨(q.1/H,x),⟨ht',hx⟩,rfl⟩, ?_⟩
      rw [map_smul]
      apply Prod.ext
      · change (q.1/H) * (A x).1 = q.1
        rw [hxF x hx, div_mul_cancel₀ _ hu.ne']
      · exact he
  change (volume (facePyramid F)).toReal = H * volume.real B / _
  rw [← normalCoordinates_volume u (facePyramid F), show normalCoordinates u '' facePyramid F =
    normalPyramid H B from he]
  exact volume_normalPyramid hu hc

theorem h_smul_normal (K : Body m) (u : Space m) {c : ℝ} (hc : 0 ≤ c) :
    h K (c • u) = c * h K u := by
  apply le_antisymm
  · apply (support_le K (innerSL ℝ (c • u))).mpr
    intro y hy
    change ⟪c • u,y⟫ ≤ c * h K u
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (le_support K (innerSL ℝ u) hy) hc
  · obtain ⟨x, hx, hmax⟩ := support_attained K (innerSL ℝ u)
    have hs := le_support K (innerSL ℝ (c • u)) hx
    change ⟪c • u,x⟫ ≤ h K (c • u) at hs
    change ⟪u,x⟫ = h K u at hmax
    rwa [real_inner_smul_left, hmax] at hs

theorem exists_unitNormal_of_mem_polytopeFaces {K : Body m} {hK : IsPolytope K}
    {F : Set (Space m)} (hF : F ∈ polytopeFaces K hK) :
    ∃ u : Sphere m, F = exposedFace K u.val := by
  obtain ⟨u,hu,rfl⟩ := mem_polytopeFaces.mp hF
  have hnu := norm_pos_iff.mpr hu
  let c := ‖u‖⁻¹
  have hc : 0 < c := inv_pos.mpr hnu
  have hh : ‖c • u‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg hc.le, inv_mul_cancel₀ hnu.ne']
  refine ⟨⟨c • u, mem_sphere_zero_iff_norm.mpr hh⟩, ?_⟩
  ext x
  change (x ∈ K ∧ ⟪u,x⟫ = h K u) ↔ (x ∈ K ∧ ⟪c • u,x⟫ = h K (c • u))
  rw [h_smul_normal K u hc.le, real_inner_smul_left, mul_right_inj' hc.ne']

/-- The finite generator definition gives a finite intersection of supporting
half-spaces. A single supporting unit normal for each distinct face suffices. -/
theorem polytope_eq_iInter_face_halfspaces {K : Body (m+1)} (hK : IsPolytope K)
    (h₀ : (0 : Space (m+1)) ∈ interior (K : Set (Space (m+1))))
    (u : (F : polytopeFaces K hK) → Sphere (m+1))
    (hu : ∀ F, F.val = exposedFace K (u F).val) :
    (K : Set (Space (m+1))) = ⋂ F, {x | ⟪(u F).val,x⟫ ≤ h K (u F).val} := by
  ext x
  rw [mem_iInter]
  constructor
  · exact fun hx F ↦ le_support K (innerSL ℝ (u F).val) hx
  intro htests
  by_contra hx
  let t := gauge (K : Set (Space (m+1))) x
  have hn := mem_interior_iff_mem_nhds.mp h₀
  have ht : 1 < t := by
    apply lt_of_not_ge
    intro hle
    apply hx
    exact K.isCompact.isClosed.closure_subset_iff.mpr Subset.rfl
      ((gauge_le_one_iff_mem_closure K.convex hn).mp hle)
  have ht₀ := zero_lt_one.trans ht
  let y := t⁻¹ • x
  have hfront : y ∈ frontier (K : Set (Space (m+1))) := by
    apply (gauge_eq_one_iff_mem_frontier K.convex hn).mp
    rw [show y = t⁻¹ • x from rfl, gauge_smul_of_nonneg (inv_nonneg.mpr ht₀.le), smul_eq_mul]
    exact inv_mul_cancel₀ ht₀.ne'
  obtain ⟨v,hv,hy⟩ := exists_normal_of_mem_frontier ⟨0,h₀⟩ hfront
  let F : polytopeFaces K hK := ⟨exposedFace K v, mem_polytopeFaces.mpr ⟨v,hv,rfl⟩⟩
  have hyF : y ∈ exposedFace K (u F).val := by
    rw [← hu F]
    exact hy
  have hp : 0 < h K (u F).val := by
    apply support_pos_of_zero_mem_interior h₀
    exact fun h ↦ zero_ne_one (by simpa only [h, norm_zero] using mem_sphere_zero_iff_norm.mp (u F).property)
  have htest : ⟪(u F).val,x⟫ ≤ h K (u F).val := htests F
  have hxy : t • y = x := by simp [y, smul_smul, ht₀.ne']
  rw [← hxy, real_inner_smul_right, hyF.2] at htest
  nlinarith [mul_pos (sub_pos.mpr ht) hp]

/-- The facet-pyramid formula for a full-dimensional polytope with the origin
in its interior. Each face is counted once. The support number is the
orthogonal distance to its supporting hyperplane. -/
theorem facet_pyramid_formula {K : Body (m+1)} (hK : IsPolytope K)
    (h₀ : (0 : Space (m+1)) ∈ interior (K : Set (Space (m+1)))) :
    ∃ u : (F : polytopeFaces K hK) → Sphere (m+1),
      (∀ F, F.val = exposedFace K (u F).val) ∧
      (m+1 : ℝ) * bodyVolume K = ∑ F, h K (u F).val * exposedFaceArea K (u F) := by
  classical
  choose u hu using fun F : polytopeFaces K hK ↦ exists_unitNormal_of_mem_polytopeFaces F.property
  refine ⟨u,hu,?_⟩
  rw [bodyVolume_eq_sum_facePyramids hK h₀, ← Finset.sum_coe_sort, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F _
  have hn : (u F).val ≠ 0 := by
    intro he
    have hh := mem_sphere_zero_iff_norm.mp (u F).property
    rw [he, norm_zero] at hh
    exact zero_ne_one hh
  rw [hu F, volume_facePyramid_eq_support_mul_area K (u F) (support_pos_of_zero_mem_interior h₀ hn)]
  field_simp

/-- The positive atomic face measure integrates the body's own support function
to its volume times the dimension. Its weights are volumes of
tangential faces, and every other support test has the indicated finite sum. -/
theorem exists_facet_measure_diagonal {K : Body (m+1)} (hK : IsPolytope K)
    (h₀ : (0 : Space (m+1)) ∈ interior (K : Set (Space (m+1)))) :
    ∃ (μ : FiniteMeasure (Sphere (m+1))) (u : (F : polytopeFaces K hK) → Sphere (m+1)),
      (∀ F, F.val = exposedFace K (u F).val) ∧
      (∀ P : Body (m+1), ∫ v, sphereSupport P v ∂μ =
        ∑ F, h P (u F).val * bodyVolume (projectedFace K (u F))) ∧
      ∫ v, sphereSupport K v ∂μ = (m+1 : ℝ) * mixedVolume (fun _ ↦ K) := by
  classical
  obtain ⟨u,hu,hvol⟩ := facet_pyramid_formula hK h₀
  let w (F : polytopeFaces K hK) : NNReal :=
    ⟨exposedFaceArea K (u F), ENNReal.toReal_nonneg⟩
  let atom (F : polytopeFaces K hK) : FiniteMeasure (Sphere (m+1)) :=
    w F • ⟨Measure.dirac (u F), inferInstance⟩
  let μ := ∑ F, atom F
  have hint (P : Body (m+1)) (F : polytopeFaces K hK) :
      Integrable (sphereSupport P) (atom F : Measure (Sphere (m+1))) := by
    change Integrable _ ((w F) • Measure.dirac (u F))
    exact (integrable_dirac (by simp)).smul_measure_nnreal
  have hsum (P : Body (m+1)) : ∫ v, sphereSupport P v ∂μ =
      ∑ F, h P (u F).val * bodyVolume (projectedFace K (u F)) := by
    rw [show (μ : Measure (Sphere (m+1))) =
        ∑ F : polytopeFaces K hK, (atom F : Measure (Sphere (m+1))) from
        FiniteMeasure.toMeasure_sum (s := Finset.univ) (ν := atom),
      integral_finsetSum_measure (fun i _ ↦ hint P i)]
    apply Finset.sum_congr rfl
    intro F _
    change (∫ v, sphereSupport P v ∂((w F) • Measure.dirac (u F))) = _
    rw [integral_smul_nnreal_measure, integral_dirac, projectedFace_volume, mul_comm]
    rfl
  exact ⟨μ,u,hu,hsum, by
    rw [hsum K, mixedVolume_self, hvol]
    simp only [projectedFace_volume]⟩

/-- Along the whole positive Minkowski pencil K+tL, the same finite list of
normals gives a recursion for volume in terms of the projected faces in
dimension m. The second summand may be lower-dimensional. -/
theorem facet_pencil_formula {K L : Body (m+1)} (hK : IsPolytope K) (hL : IsPolytope L)
    (h₀ : (0 : Space (m+1)) ∈ interior (K : Set (Space (m+1)))) (hL₀ : 0 ∈ L) :
    ∃ u : (F : polytopeFaces (K+L) (hK.add hL)) → Sphere (m+1),
      (∀ F, F.val = exposedFace (K+L) (u F).val) ∧
      ∀ t : ℝ, 0 < t →
        ((K+t • L : Body (m+1)) : Set (Space (m+1))) =
          (⋂ F, {x | ⟪(u F).val,x⟫ ≤ h K (u F).val + t * h L (u F).val}) ∧
        (m+1 : ℝ) * bodyVolume (K+t • L) =
          ∑ F, (h K (u F).val + t * h L (u F).val) *
            bodyVolume (projectedFace K (u F) + t • projectedFace L (u F)) := by
  classical
  let faces := polytopeFaces (K+L) (hK.add hL)
  choose u hu using fun F : faces ↦ exists_unitNormal_of_mem_polytopeFaces F.property
  refine ⟨u, hu, ?_⟩
  intro t ht
  let Q := K+t • L
  have hQ : IsPolytope Q := hK.add (hL.smul t)
  have h₀Q : (0 : Space (m+1)) ∈ interior (Q : Set (Space (m+1))) := by
    apply interior_mono (t := (Q : Set (Space (m+1)))) (s := (K : Set (Space (m+1)))) _ h₀
    intro x hx
    exact ⟨x,hx,t • (0 : Space (m+1)),smul_mem_smul_set hL₀,by simp⟩
  have hnu (F : faces) : (u F).val ≠ 0 := by
    intro he
    have hh := mem_sphere_zero_iff_norm.mp (u F).property
    simp only [he,norm_zero,zero_ne_one] at hh
  let f (F : faces) : polytopeFaces Q hQ :=
    ⟨exposedFace Q (u F).val, mem_polytopeFaces.mpr ⟨_,hnu F,rfl⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro F G he
      apply Subtype.ext
      rw [hu F, hu G]
      exact (exposedFace_pencil_eq_iff K L _ _ ht).mp (congrArg Subtype.val he)
    · intro G
      obtain ⟨v,hv,hG⟩ := mem_polytopeFaces.mp G.property
      let F : faces := ⟨exposedFace (K+L) v, mem_polytopeFaces.mpr ⟨v,hv,rfl⟩⟩
      refine ⟨F, Subtype.ext ?_⟩
      rw [hG]
      exact (exposedFace_pencil_eq_iff K L _ _ ht).mpr (hu F).symm
  let e := Equiv.ofBijective f hbij
  constructor
  · let v (G : polytopeFaces Q hQ) := u (e.symm G)
    have hv (G : polytopeFaces Q hQ) : G.val = exposedFace Q (v G).val := by
      exact congrArg Subtype.val (e.apply_symm_apply G).symm
    rw [polytope_eq_iInter_face_halfspaces hQ h₀Q v hv]
    ext x
    simp only [mem_iInter, mem_setOf_eq]
    constructor
    · intro h F
      simpa only [v, Equiv.symm_apply_apply, Q, h_add, h_smul ht.le] using h (e F)
    · intro h G
      simpa only [v,Q,h_add,h_smul ht.le] using h (e.symm G)
  rw [bodyVolume_eq_sum_facePyramids hQ h₀Q, ← Finset.sum_coe_sort,
    ← e.sum_comp (fun F ↦ volume.real (facePyramid F.val)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F _
  change (m+1 : ℝ) * volume.real (facePyramid (exposedFace Q (u F).val)) = _
  rw [volume_facePyramid_eq_support_mul_area Q (u F) (support_pos_of_zero_mem_interior h₀Q (hnu F)),
    ← projectedFace_volume, show Q = K+t • L from rfl, h_add, h_smul ht.le, projectedFace_add,
    projectedFace_smul L _ ht]
  field_simp

/-- The region swept out by one exposed face as its supporting hyperplane
moves from parameter s to t along the Minkowski pencil K+rL. -/
def sweptFace (K L : Body (m+1)) (u : Sphere (m+1)) (s t : ℝ) : Set (Space (m+1)) :=
  {x | ∃ r ∈ Icc s t, x ∈ exposedFace (K+r • L) u.val}

theorem isCompact_sweptFace (K L : Body (m+1)) (u : Sphere (m+1)) {s t : ℝ} (hs : 0 < s) :
    IsCompact (sweptFace K L u s t) := by
  let p := fun q : ℝ × Space (m+1) × Space (m+1) ↦ q.2.1 + q.1 • q.2.2
  have he : sweptFace K L u s t =
      p '' (Icc s t ×ˢ (exposedFace K u.val ×ˢ exposedFace L u.val)) := by
    ext x
    constructor
    · rintro ⟨r,hr,hx⟩
      rw [exposedFace_add, exposedFace_smul_body L _ (hs.trans_le hr.1)] at hx
      obtain ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩ := hx
      exact ⟨(r,a,b),⟨hr,ha,hb⟩,rfl⟩
    · rintro ⟨⟨r,a,b⟩,⟨hr,ha,hb⟩,rfl⟩
      refine ⟨r,hr,?_⟩
      rw [exposedFace_add, exposedFace_smul_body L _ (hs.trans_le hr.1)]
      exact Set.add_mem_add ha (Set.smul_mem_smul_set hb)
  rw [he]
  exact (isCompact_Icc.prod (((isExposed_exposedFace K u.val).isCompact K.isCompact).prod
    ((isExposed_exposedFace L u.val).isCompact L.isCompact))).image (by dsimp [p]; fun_prop)

private theorem real_volume_prod_sections {T : Set (ℝ × Space m)} (hc : IsCompact T) :
    volume.real T = ∫ y : ℝ, volume.real ((fun x : Space m ↦ (y,x)) ⁻¹' T) := by
  have hi : Integrable (T.indicator (1 : ℝ × Space m → ℝ)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, integrable_indicator_iff hc.measurableSet]
    exact integrableOn_const hc.measure_lt_top.ne
  rw [← integral_indicator_one hc.measurableSet, Measure.volume_eq_prod, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with y
  exact integral_indicator_one (hc.measurableSet.preimage (by fun_prop : Measurable (fun x : Space m ↦ (y,x))))

/-- The volume swept by one moving exposed face is its normal speed times
the time integral of its tangential area. -/
theorem volume_sweptFace (K L : Body (m+1)) (u : Sphere (m+1)) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (hg : 0 < h L u.val) :
    volume.real (sweptFace K L u s t) =
      h L u.val * ∫ r in s..t, bodyVolume (projectedFace (K+r • L) u) := by
  classical
  let H := h K u.val
  let g := h L u.val
  let A := normalCoordinates u
  let T := A '' sweptFace K L u s t
  let κ := fun y : ℝ ↦ (y-H)/g
  let J := Icc (H+s*g) (H+t*g)
  let f := fun r : ℝ ↦ bodyVolume (projectedFace (K+r • L) u)
  have hg' : 0 < g := hg
  have hcard (r : ℝ) : κ (H+r*g) = r := by simp [κ, hg'.ne']
  have coord (r : ℝ) (hr : 0 < r) (x : Space (m+1)) (hx : x ∈ exposedFace (K+r • L) u.val) :
      (A x).1 = H + r*g := by
    rw [show (A x).1 = ⟪u.val,x⟫ from normalCoordinates_fst _ _, hx.2, h_add, h_smul hr.le]
  have belongs (r : ℝ) (hr : r ∈ Icc s t) : H+r*g ∈ J :=
    ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_right hr.1 hg'.le),
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hr.2 hg'.le)⟩
  have slices (y : ℝ) : volume.real ((fun x : Space m ↦ (y,x)) ⁻¹' T) = J.indicator (f ∘ κ) y := by
    by_cases hy : y ∈ J
    · rw [indicator_of_mem hy]
      have hr : κ y ∈ Icc s t := ⟨(le_div_iff₀ hg').mpr (by linarith [hy.1]),
        (div_le_iff₀ hg').mpr (by linarith [hy.2])⟩
      change volume.real _ = volume.real ((fun x ↦ (A x).2) '' exposedFace (K+κ y • L) u.val)
      congr 1
      ext x
      constructor
      · rintro ⟨q,⟨r,hr',hq⟩,hqx⟩
        have hyr : H+r*g = y := (coord r (hs.trans_le hr'.1) q hq).symm.trans (congrArg Prod.fst hqx)
        have he : κ y = r := hyr ▸ hcard r
        exact ⟨q, he.symm ▸ hq, congrArg Prod.snd hqx⟩
      · rintro ⟨q,hq,he⟩
        refine ⟨q,⟨κ y,hr,hq⟩,Prod.ext ?_ he⟩
        rw [coord _ (hs.trans_le hr.1) q hq]
        dsimp [κ]
        field_simp [hg'.ne']
        ring
    · rw [indicator_of_notMem hy]
      have hempty : ((fun x : Space m ↦ (y,x)) ⁻¹' T) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨q,⟨r,hr,hq⟩,hqx⟩
        have he : H+r*g = y := (coord r (hs.trans_le hr.1) q hq).symm.trans (congrArg Prod.fst hqx)
        exact hy (he ▸ belongs r hr)
      simp [hempty]
  change (volume (sweptFace K L u s t)).toReal = _
  rw [← normalCoordinates_volume u (sweptFace K L u s t)]
  change volume.real T = _
  rw [real_volume_prod_sections ((isCompact_sweptFace K L u hs).image A.continuous_of_finiteDimensional)]
  change (∫ y : ℝ, volume.real ((fun x : Space m ↦ (y,x)) ⁻¹' T)) = _
  rw [show (∫ y : ℝ, volume.real ((fun x : Space m ↦ (y,x)) ⁻¹' T)) =
    ∫ y, J.indicator (f ∘ κ) y from integral_congr_ae (.of_forall slices)]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (add_le_add (le_refl H) (mul_le_mul_of_nonneg_right hst hg'.le))]
  change (∫ y in (H+s*g)..(H+t*g), f ((y-H)/g)) = g * ∫ r in s..t, f r
  rw [intervalIntegral.integral_comp_sub_right (fun y ↦ f (y/g)) H,
    intervalIntegral.integral_comp_div f hg'.ne']
  simp [hg'.ne', smul_eq_mul]

private def arrival (K L : Body (m+1)) (u : Sphere (m+1)) (x : Space (m+1)) :=
  normalForm L u.val x - h K u.val / h L u.val

private theorem arrival_le_iff {K L : Body (m+1)} {u : Sphere (m+1)} (hg : 0 < h L u.val)
    (x : Space (m+1)) (r : ℝ) :
    arrival K L u x ≤ r ↔ ⟪u.val,x⟫ ≤ h K u.val + r * h L u.val := by
  change (h L u.val)⁻¹ * ⟪u.val,x⟫ - h K u.val / h L u.val ≤ r ↔ _
  rw [inv_mul_eq_div, ← sub_div, div_le_iff₀ hg]
  constructor <;> intro hh <;> linarith

private theorem arrival_eq_iff {K L : Body (m+1)} {u : Sphere (m+1)} (hg : 0 < h L u.val)
    (x : Space (m+1)) (r : ℝ) :
    arrival K L u x = r ↔ ⟪u.val,x⟫ = h K u.val + r * h L u.val := by
  change (h L u.val)⁻¹ * ⟪u.val,x⟫ - h K u.val / h L u.val = r ↔ _
  rw [inv_mul_eq_div, ← sub_div, div_eq_iff hg.ne']
  constructor <;> intro hh <;> linarith

private theorem arrival_le_of_mem {K L : Body (m+1)} {u : Sphere (m+1)} (hg : 0 < h L u.val)
    {x : Space (m+1)} {r : ℝ} (hr : 0 ≤ r) (hx : x ∈ K+r • L) : arrival K L u x ≤ r := by
  apply (arrival_le_iff hg x r).mpr
  simpa only [h_add, h_smul hr] using
    (show ⟪u.val,x⟫ ≤ h (K+r • L) u.val from le_support _ (innerSL ℝ u.val) hx)

private theorem arrival_eq_of_mem_face {K L : Body (m+1)} {u : Sphere (m+1)} (hg : 0 < h L u.val)
    {x : Space (m+1)} {r : ℝ} (hr : 0 ≤ r) (hx : x ∈ exposedFace (K+r • L) u.val) :
    arrival K L u x = r := (arrival_eq_iff hg x r).mpr (by simpa only [h_add, h_smul hr] using hx.2)

private theorem volume_level_linear (f : Space m →ₗ[ℝ] ℝ) (a : ℝ) (hex : ∃ y, f y ≠ a) :
    volume {x | f x = a} = 0 := by
  let T : AffineSubspace ℝ (Space m) :=
    { carrier := {x | f x = a}
      smul_vsub_vadd_mem' := by
        intro c x y z hx hy hz
        change f (c • (x-y) + z) = a
        change f x = a at hx
        change f y = a at hy
        change f z = a at hz
        simp [hx,hy,hz] }
  apply Measure.addHaar_affineSubspace volume T
  intro htop
  obtain ⟨y,hy⟩ := hex
  apply hy
  change y ∈ T
  rw [htop]
  exact Set.mem_univ y

/-- Swept faces of distinct directions from the common fan overlap only on a
volume-null affine hyperplane. This allows their ordinary volumes to be added. -/
theorem aeDisjoint_sweptFaces (K L : Body (m+1)) {u v : Sphere (m+1)}
    {s t : ℝ} (hs : 0 < s) (hu : 0 < h L u.val) (hv : 0 < h L v.val)
    (hne : exposedFace (K+L) u.val ≠ exposedFace (K+L) v.val) :
    AEDisjoint volume (sweptFace K L u s t) (sweptFace K L v s t) := by
  let f := normalForm L u.val - normalForm L v.val
  let c := h K u.val / h L u.val - h K v.val / h L v.val
  have hlevel (x : Space (m+1)) : f x = c ↔ arrival K L u x = arrival K L v x := by
    simp only [f,c,arrival,LinearMap.sub_apply]
    constructor <;> intro he <;> linarith
  have hp : ∃ x, f x ≠ c := by
    by_contra! hall
    apply hne
    ext x
    change (_ ∧ _ = _) ↔ (_ ∧ _ = _)
    simp only [h_add]
    have eu := arrival_eq_iff (K := K) hu x 1
    have ev := arrival_eq_iff (K := K) hv x 1
    simp only [one_mul] at eu ev
    rw [← eu, ← ev, (hlevel x).mp (hall x)]
  apply measure_mono_null (t := {x | f x = c}) _ (volume_level_linear f c hp)
  rintro x ⟨⟨r,hr,hrx⟩,⟨q,hq,hqx⟩⟩
  apply (hlevel x).mpr
  have eu := arrival_eq_of_mem_face hu (hs.trans_le hr.1).le hrx
  have ev := arrival_eq_of_mem_face hv (hs.trans_le hq.1).le hqx
  exact le_antisymm ((arrival_le_of_mem hu (hs.trans_le hq.1).le hqx.1).trans_eq ev.symm)
    ((arrival_le_of_mem hv (hs.trans_le hr.1).le hrx.1).trans_eq eu.symm)

/-- Exact finite-increment first-variation formula for two polytopes with the
origin in their interiors. Each exposed face moves at the speed prescribed by
the support function of L. The same normals work on every positive interval. -/
theorem facet_pencil_volume_increment {K L : Body (m+1)} (hK : IsPolytope K) (hL : IsPolytope L)
    (hK₀ : (0 : Space (m+1)) ∈ interior (K : Set (Space (m+1))))
    (hL₀ : (0 : Space (m+1)) ∈ interior (L : Set (Space (m+1)))) :
    ∃ u : (F : polytopeFaces (K+L) (hK.add hL)) → Sphere (m+1),
      (∀ F, F.val = exposedFace (K+L) (u F).val) ∧
      ∀ s t : ℝ, 0 < s → s ≤ t →
        bodyVolume (K+t • L) - bodyVolume (K+s • L) =
          ∑ F, h L (u F).val * ∫ r in s..t, bodyVolume (projectedFace (K+r • L) (u F)) := by
  classical
  let faces := polytopeFaces (K+L) (hK.add hL)
  obtain ⟨u,hu,hpencil⟩ := facet_pencil_formula hK hL hK₀ (interior_subset hL₀)
  refine ⟨u,hu,?_⟩
  intro s t hs hst
  let Q (r : ℝ) := K+r • L
  let A (i : faces) := sweptFace K L (u i) s t
  have hi (i : faces) : (u i).val ≠ 0 := by
    intro he
    have hn := mem_sphere_zero_iff_norm.mp (u i).property
    simp only [he, norm_zero, zero_ne_one] at hn
  have hg (i : faces) : 0 < h L (u i).val := support_pos_of_zero_mem_interior hL₀ (hi i)
  have hp (r : ℝ) (hr : 0 < r) (x : Space (m+1)) :
      x ∈ Q r ↔ ∀ i : faces, arrival K L (u i) x ≤ r := by
    change x ∈ ((K+r • L : Body (m+1)) : Set (Space (m+1))) ↔ _
    rw [(hpencil r hr).1]
    simp only [mem_iInter, mem_setOf_eq, arrival_le_iff (hg _)]
    rfl
  have ht := hs.trans_le hst
  have hcover : (Q t : Set (Space (m+1))) = (Q s : Set (Space (m+1))) ∪ ⋃ i, A i := by
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · intro hxt
      by_cases hxs : x ∈ Q s
      · exact Or.inl hxs
      · right
        have hn : ¬ ∀ i, arrival K L (u i) x ≤ s := fun hall ↦ hxs ((hp s hs x).mpr hall)
        push Not at hn
        obtain ⟨j,hj⟩ := hn
        letI : Nonempty faces := ⟨j⟩
        obtain ⟨i,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset faces)
          (fun i ↦ arrival K L (u i) x) Finset.univ_nonempty
        let r := arrival K L (u i) x
        have hsr : s < r := hj.trans_le (hmax j (Finset.mem_univ _))
        have hrx : x ∈ Q r := (hp r (hs.trans hsr) x).mpr (fun j ↦ hmax j (Finset.mem_univ _))
        refine ⟨i,r,⟨hsr.le,(hp t ht x).mp hxt i⟩,hrx,?_⟩
        rw [h_add, h_smul (hs.trans hsr).le]
        exact (arrival_eq_iff (hg i) x r).mp rfl
    · rintro (hx | ⟨i,r,hr,hx⟩)
      · exact (hp t ht x).mpr fun i ↦ ((hp s hs x).mp hx i).trans hst
      · exact (hp t ht x).mpr fun j ↦ (arrival_le_of_mem (hg j) (hs.trans_le hr.1).le hx.1).trans hr.2
  have hc (i : faces) : IsCompact (A i) := isCompact_sweptFace _ _ _ hs
  have hd (i j : faces) (hn : i ≠ j) : AEDisjoint volume (A i) (A j) := by
    apply aeDisjoint_sweptFaces _ _ hs (hg i) (hg j)
    exact fun he ↦ hn (Subtype.ext ((hu i).trans (he.trans (hu j).symm)))
  have hsum : volume.real (⋃ i, A i) = ∑ i, volume.real (A i) := by
    simpa using (measureReal_biUnion_finset₀ (μ := volume) (s := Finset.univ) (f := A)
      (fun i _ j _ hij ↦ hd i j hij) (fun i _ ↦ (hc i).measurableSet.nullMeasurableSet)
      (fun i _ ↦ (hc i).measure_lt_top.ne))
  have hdis : AEDisjoint volume (Q s : Set (Space (m+1))) (⋃ i, A i) := by
    rw [AEDisjoint, inter_iUnion, measure_iUnion_null_iff]
    intro i
    let c := h K (u i).val + s * h L (u i).val
    have hcpos : 0 < c := add_pos (support_pos_of_zero_mem_interior hK₀ (hi i)) (mul_pos hs (hg i))
    apply measure_mono_null (t := {x | (innerSL ℝ (u i).val) x = c}) _
      (volume_level_linear _ _ ⟨0, by simpa using hcpos.ne⟩)
    rintro x ⟨hxs,r,hr,hxf⟩
    have he := arrival_eq_of_mem_face (hg i) (hs.trans_le hr.1).le hxf
    have hr' := (hp s hs x).mp hxs i
    exact (arrival_eq_iff (hg i) x s).mp (le_antisymm hr' (hr.1.trans_eq he.symm))
  have hcu : IsCompact (⋃ i, A i) := isCompact_iUnion hc
  have hvol : bodyVolume (Q t) = bodyVolume (Q s) + ∑ i, volume.real (A i) := by
    unfold bodyVolume
    rw [hcover, measureReal_union₀ hcu.measurableSet.nullMeasurableSet hdis
      (Q s).isCompact.measure_lt_top.ne hcu.measure_lt_top.ne, hsum]
  change bodyVolume (Q t) - bodyVolume (Q s) = _
  rw [hvol, add_sub_cancel_left]
  exact Finset.sum_congr rfl (fun i _ ↦ volume_sweptFace _ _ _ hs hst (hg i))

end AFEquality
