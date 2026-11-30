/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChartFlats
import AFEquality.ChartFaceVolume
import AFEquality.EnvelopeNullMass
import AFEquality.AtomicSupport

/-! The diagonal chart formula for polytopes. The chart region is an
arbitrary set. Its slope image is a finite union of projected faces. -/

noncomputable section
namespace AFEquality.Extrusion
open Set MeasureTheory
open scoped RealInnerProductSpace

private theorem aeDisjoint_slope_fibers {n : ℕ} (φ : Space n → ℝ) {x y : Space n} (hne : x ≠ y) :
    AEDisjoint volume {p : Space n | innerSL ℝ p ∈ subgradOn univ φ x}
      {p : Space n | innerSL ℝ p ∈ subgradOn univ φ y} := by
  let S : Set (Space n) := {x,y}
  have fin : S.Finite := (finite_singleton y).insert x
  have hx : x ∈ S := by simp [S]
  have hy : y ∈ S := by simp [S]
  have H := ae_unique_tilted_minimizer fin.isCompact ⟨x,hx⟩ (fin.continuousOn φ)
  rw [AEDisjoint,measure_eq_zero_iff_ae_notMem]
  filter_upwards [H] with p unique
  rintro ⟨px,py⟩
  have min {a : Space n} (ha : innerSL ℝ p ∈ subgradOn univ φ a) :
      IsMinOn (fun z => φ z-⟪p,z⟫) S a := by
    apply isMinOn_iff.mpr
    intro z _
    have h := ha z trivial
    change φ a + ⟪p,z-a⟫ ≤ φ z at h
    rw [inner_sub_right] at h
    linarith
  exact hne (unique.unique ⟨hx,min px⟩ ⟨hy,min py⟩)

private theorem chart_exposedFace {n : ℕ} (i : Fin (n+1)) (K : Body (n+1)) (x : Space n) :
    exposedFace K (gnomonic i x).val = exposedFace K (chartVector i x) := by
  have neg : (gnomonic i x).val i < 0 := (gnomonicHomeomorph i x).property
  have e := chartVector_scaled i neg
  change (-((gnomonic i x).val i)) • chartVector i (chartInverse i (gnomonic i x)) = _ at e
  rw [chartInverse_gnomonic] at e
  rw [← e]
  ext z
  change (z ∈ K ∧ ⟪_ • _,z⟫ = h K (_ • _)) ↔ _
  rw [real_inner_smul_left,h_smul_normal K _ (neg_pos.mpr neg).le]
  exact and_congr_right fun _ => mul_right_inj' (neg_pos.mpr neg).ne'

/-- The same finite face weights represent the spherical area measure of a
polytope and its ordinary Monge–Ampère mass in a chart. On the latter side
each weight is multiplied by minus the coordinate of its outward unit normal. -/
theorem polytopal_diagonal_chart_mass {m : ℕ} (i : Fin (m+2)) (K : Body (m+2)) (hK : IsPolytope K) :
    ∃ S : Finset (Sphere (m+2)),
      (mixedAreaMeasure (fun _ : Fin (m+1) => K) : Measure _) =
        weightedAtoms S (fun u => bodyVolume (projectedFace K u)) ∧
      ∀ D : Set (Space (m+1)), mongeAmpereMass univ D (chartFunction i K) =
        ∑ u ∈ S, (gnomonic i '' D).indicator
          (fun v => (-v.val i)*bodyVolume (projectedFace K v)) u := by
  classical
  obtain ⟨S,hn,hS,formula⟩ := polytopal_face_weights_all_tests (fun _ : Fin (m+1) => K) (fun _ => hK)
  simp only [mixedVolume_self] at hn hS formula
  refine ⟨S,(mixedAreaMeasure_represents _).unique ⟨inferInstance,fun P =>
    (weightedAtoms_integral S _ (fun u _ => hn u) (sphereSupport P)).trans (formula P)⟩,?_⟩
  intro D
  let F (u : Sphere (m+2)) := dropCoordinate i '' exposedFace K u.val
  have comp (u) : IsCompact (F u) := ((isExposed_exposedFace K u.val).isCompact K.isCompact).image
    (dropCoordinate i).continuous_of_finiteDimensional
  have finiteF : (range F).Finite := ((finite_exposedFaces hK).image (fun A => dropCoordinate i '' A)).subset
    (by rintro _ ⟨u,rfl⟩; exact ⟨_,⟨u.val,rfl⟩,rfl⟩)
  have fiber (x : Space (m+1)) :
      {p : Space (m+1) | innerSL ℝ p ∈ subgradOn univ (chartFunction i K) x} = F (gnomonic i x) := by
    ext p
    rw [mem_setOf_eq,subgrad_chartFunction_iff]
    unfold F
    rw [chart_exposedFace]
  let G := gnomonic i '' D
  let T := S.filter (· ∈ G)
  have image : {p : Space (m+1) | innerSL ℝ p ∈ subgradientImage univ D (chartFunction i K)} =
      (⋃ u ∈ T, F u) ∪ ⋃₀ (F '' (G \ (S : Set _))) := by
    ext p
    constructor
    · rintro ⟨x,hx,hp⟩
      let u := gnomonic i x
      have hu : u ∈ G := ⟨x,hx,rfl⟩
      have hm : p ∈ F u := (Set.ext_iff.mp (fiber x) p).mp hp
      by_cases h : u ∈ S
      · exact Or.inl (mem_iUnion₂.mpr ⟨u,Finset.mem_filter.mpr ⟨h,hu⟩,hm⟩)
      · exact Or.inr (mem_sUnion.mpr ⟨F u,⟨u,⟨hu,h⟩,rfl⟩,hm⟩)
    · rintro (h | h)
      · obtain ⟨u,hu,hp⟩ := mem_iUnion₂.mp h
        obtain ⟨x,hx,rfl⟩ := (Finset.mem_filter.mp hu).2
        exact ⟨x,hx,(Set.ext_iff.mp (fiber x) p).mpr hp⟩
      · obtain ⟨_,⟨u,hu,rfl⟩,hp⟩ := mem_sUnion.mp h
        obtain ⟨x,hx,rfl⟩ := hu.1
        exact ⟨x,hx,(Set.ext_iff.mp (fiber x) p).mpr hp⟩
  have null : volume (⋃₀ (F '' (G \ (S : Set _)))) = 0 := by
    apply (measure_sUnion_null_iff (finiteF.subset (image_subset_range ..)).countable).mpr
    rintro _ ⟨u,⟨⟨x,hx,eq⟩,hs⟩,rfl⟩
    have neg : u.val i < 0 := eq ▸ (gnomonicHomeomorph i x).property
    apply (measureReal_eq_zero_iff (comp u).measure_lt_top.ne).mp
    rw [show volume.real (F u) = _ from horizontal_face_volume i K u neg,
      not_ne_iff.mp (fun h => hs (hS u h)),mul_zero]
  have disj : (T : Set _).Pairwise (fun u v => AEDisjoint volume (F u) (F v)) := by
    intro u hu v hv hne
    obtain ⟨x,_,rfl⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨y,_,rfl⟩ := (Finset.mem_filter.mp hv).2
    rw [← fiber,← fiber]
    exact aeDisjoint_slope_fibers _ (fun h => hne (congrArg (gnomonic i) h))
  rw [mongeAmpereMass,image,measureReal_def,
    measure_congr (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr null))]
  change volume.real (⋃ u ∈ T, F u) = _
  rw [measureReal_biUnion_finset₀ disj (fun u _ => (comp u).measurableSet.nullMeasurableSet)
    (fun u _ => (comp u).measure_lt_top.ne)]
  change ∑ u ∈ S.filter (· ∈ G), volume.real (F u) = _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : u ∈ G
  · have neg : u.val i < 0 := by
      obtain ⟨x,_,rfl⟩ := hu
      exact (gnomonicHomeomorph i x).property
    rw [if_pos hu,Set.indicator_of_mem hu]
    exact horizontal_face_volume i K u neg
  · rw [if_neg hu,Set.indicator_of_notMem hu]

end AFEquality.Extrusion
