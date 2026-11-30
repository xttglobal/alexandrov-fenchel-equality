/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolytopeFormula
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Polyhedral support parametrizations by a fixed finite list of normals. -/

noncomputable section

namespace AFEquality.FacetMatrix

open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Almost every support-height vector is in general position. At any set of
simultaneously active hyperplanes the normal-coordinate map is surjective. -/
theorem ae_independent_active_normals {n : ℕ} (u : ι → Space n) :
    ∀ᵐ b : ι → ℝ, ∀ I : Finset ι, (∃ x : Space n, ∀ i : I, ⟪u i,x⟫ = b i) →
      Function.Surjective (fun x : Space n => fun i : I => ⟪u i,x⟫) := by
  classical
  apply ae_all_iff.2
  intro I
  let E : Space n →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun i => (innerSL ℝ (u i)).toLinearMap
  let π : (ι → ℝ) →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun i => LinearMap.proj (i : ι)
  have hπ : Function.Surjective π := by
    intro y
    refine ⟨fun i => if hi : i ∈ I then y ⟨i,hi⟩ else 0, funext fun i => ?_⟩
    change (if hi : (i : ι) ∈ I then y ⟨i,hi⟩ else 0) = y i
    simp
  by_cases he : Function.Surjective E
  · exact Eventually.of_forall fun _ _ => he
  let bad := E.range.comap π
  have hbad : bad ≠ ⊤ := by
    intro h
    have hn := LinearMap.range_le_iff_comap.mpr h
    rw [LinearMap.range_eq_top.mpr hπ] at hn
    exact he (LinearMap.range_eq_top.mp (top_le_iff.mp hn))
  have hz := MeasureTheory.Measure.addHaar_submodule (MeasureTheory.volume : MeasureTheory.Measure (ι → ℝ)) bad hbad
  have hao : ∀ᵐ b : ι → ℝ, b ∉ bad := (MeasureTheory.ae_iff.mpr (by simpa using hz))
  filter_upwards [hao] with b hb
  rintro ⟨x,hx⟩
  exact (hb ⟨x,funext hx⟩).elim

/-- Arbitrarily small perturbations of the heights make at most `n` of the
prescribed supporting hyperplanes meet, including at boundary points. -/
theorem dense_simple_heights {n : ℕ} (u : ι → Space n) :
    Dense {b : ι → ℝ | ∀ (I : Finset ι) (x : Space n), (∀ i : I, ⟪u i,x⟫ = b i) → I.card ≤ n} := by
  apply MeasureTheory.Measure.dense_of_ae (μ := MeasureTheory.volume)
  filter_upwards [ae_independent_active_normals u] with b hb
  intro I x hx
  let E : Space n →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun i => (innerSL ℝ (u i)).toLinearMap
  have hE : Function.Surjective E := hb I ⟨x,hx⟩
  simpa using LinearMap.finrank_le_finrank_of_surjective hE

/-- The intersection of the half-spaces with normal `u i` and height `b i`. -/
def supportRegion {n : ℕ} (u : ι → Space n) (b : ι → ℝ) : Set (Space n) :=
  {x | ∀ i, ⟪u i,x⟫ ≤ b i}

omit [DecidableEq ι] in
private theorem feasible_perturbation {n : ℕ} (u : ι → Space n) (b : ι → ℝ)
    {x v : Space n} (hx : x ∈ supportRegion u b)
    (hv : ∀ i, ⟪u i,x⟫ = b i → ⟪u i,v⟫ = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, x+t • v ∈ supportRegion u b := by
  apply eventually_all.2
  intro i
  by_cases he : ⟪u i,x⟫ = b i
  · apply Eventually.of_forall
    intro t
    simp [inner_add_right, real_inner_smul_right, hv i he, he]
  · have H : ⟪u i,x⟫ < b i := lt_of_le_of_ne (hx i) he
    have hg : Continuous (fun t : ℝ => ⟪u i,x+t • v⟫) := by fun_prop
    apply Eventually.mono ((isOpen_Iio.preimage hg).mem_nhds (show (0 : ℝ) ∈ _ by simpa using H))
    intro t ht
    exact le_of_lt ht

/-- At an extreme point the active normal evaluations determine the point
uniquely. This also covers affine-degenerate regions. -/
theorem active_normals_separate_extreme {n : ℕ} (u : ι → Space n) (b : ι → ℝ)
    {x y : Space n} (hx : x ∈ (supportRegion u b).extremePoints ℝ)
    (hy : ∀ i, ⟪u i,x⟫ = b i → ⟪u i,y⟫ = b i) : x = y := by
  have hnull (i) (hi : ⟪u i,x⟫ = b i) : ⟪u i,x-y⟫ = 0 := by rw [inner_sub_right, hi, hy i hi, sub_self]
  have hpos := feasible_perturbation u b hx.1 hnull
  have hneg := feasible_perturbation (v := -(x-y)) u b hx.1 (fun i hi => by rw [inner_neg_right, hnull i hi, neg_zero])
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ x+t • (x-y) ∈ supportRegion u b ∧ x+t • (-(x-y)) ∈ supportRegion u b :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and ((hpos.and hneg).filter_mono nhdsWithin_le_nhds)
  obtain ⟨t,ht,hp,hm⟩ := he.exists
  have H := hx.2 hp (by simpa [smul_neg,sub_eq_add_neg] using hm) (mem_openSegment_add_sub x (t • (x-y)))
  have hz : t • (x-y) = 0 := by simpa using H
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left ht.ne')

/-- The extreme points of any finite half-space intersection form a finite set. -/
theorem finite_extremePoints_supportRegion {n : ℕ} (u : ι → Space n) (b : ι → ℝ) :
    ((supportRegion u b).extremePoints ℝ).Finite := by
  classical
  let active := fun x : Space n => Finset.univ.filter (fun i => ⟪u i,x⟫ = b i)
  apply Set.Finite.of_injOn (f := active) (t := Set.univ) (fun _ _ => Set.mem_univ _) _ (Set.finite_univ)
  intro x hx y hy he
  apply active_normals_separate_extreme u b hx
  intro i hi
  have hi' : i ∈ active x := Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩
  rw [he] at hi'
  exact (Finset.mem_filter.mp hi').2

/-- A compact convex body cut out by finitely many half-spaces is a polytope
in the project's finite-vertex definition. -/
theorem isPolytope_of_supportRegion {n : ℕ} (K : Body n) (u : ι → Space n) (b : ι → ℝ)
    (he : (K : Set (Space n)) = supportRegion u b) : IsPolytope K := by
  have hf : ((K : Set (Space n)).extremePoints ℝ).Finite := he ▸ finite_extremePoints_supportRegion u b
  refine ⟨_,hf,?_⟩
  exact (closure_convexHull_extremePoints K.isCompact K.convex).symm.trans (hf.isCompact_convexHull ℝ).isClosed.closure_eq

omit [Fintype ι] [DecidableEq ι] in
theorem supportRegion_isClosed {n : ℕ} (u : ι → Space n) (b : ι → ℝ) : IsClosed (supportRegion u b) := by
  rw [show supportRegion u b = ⋂ i, {x | ⟪u i,x⟫ ≤ b i} by ext; simp [supportRegion]]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

omit [Fintype ι] [DecidableEq ι] in
/-- Feasibility of an active set is closed in the heights when the potential
witnesses range over a compact set. -/
private theorem isClosed_active_heights {n : ℕ} (u : ι → Space n) (I : Finset ι)
    (X : Set (Space n)) (hX : IsCompact X) :
    IsClosed {b : ι → ℝ | ∃ x ∈ X, x ∈ supportRegion u b ∧ ∀ i : I, ⟪u i,x⟫ = b i} := by
  letI : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let T : Set ((ι → ℝ) × X) :=
    (⋂ i, {p | ⟪u i,p.2.val⟫ ≤ p.1 i}) ∩ (⋂ i : I, {p | ⟪u i,p.2.val⟫ = p.1 i})
  have hT : IsClosed T := (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop))
  have hp := isClosedMap_fst_of_compactSpace T hT
  convert hp using 1
  ext b
  simp only [Set.mem_setOf_eq, Set.mem_image, Prod.exists, Subtype.exists, exists_prop, Set.mem_inter_iff,
    Set.mem_iInter, T, supportRegion]
  constructor
  · rintro ⟨x,hx,hp,ha⟩; exact ⟨b,x,hx,⟨hp,ha⟩,rfl⟩
  · rintro ⟨_,x,hx,⟨hp,ha⟩,rfl⟩; exact ⟨x,hx,hp,ha⟩

/-- For sufficiently small height perturbations, every set of active normals
of the perturbed intersection is still jointly active somewhere at the base
heights. Positivity and compactness of the base give a common compact bound. -/
theorem eventually_active_sets_refine {n : ℕ} (u : ι → Space n) (h : ι → ℝ)
    (hh : ∀ i, 0 < h i) (hc : IsCompact (supportRegion u h)) :
    ∀ᶠ b in 𝓝 h, ∀ (I : Finset ι), (∃ x ∈ supportRegion u b, ∀ i : I, ⟪u i,x⟫ = b i) →
      ∃ y ∈ supportRegion u h, ∀ i : I, ⟪u i,y⟫ = h i := by
  classical
  let X := (fun x : Space n => (2 : ℝ) • x) '' supportRegion u h
  have hX : IsCompact X := hc.image (by fun_prop)
  have bound : ∀ᶠ b in 𝓝 h, supportRegion u b ⊆ X := by
    have hp : ∀ᶠ b in 𝓝 h, ∀ i, b i < 2*h i := eventually_all.2 fun i =>
      (isOpen_lt (continuous_apply i) continuous_const).mem_nhds (by dsimp; linarith [hh i])
    filter_upwards [hp] with b hb
    intro x hx
    refine ⟨(2:ℝ)⁻¹ • x,?_,by simp [smul_smul]⟩
    intro i
    rw [real_inner_smul_right]
    linarith [hx i, hb i]
  apply eventually_all.2
  intro I
  by_cases he : ∃ y ∈ supportRegion u h, ∀ i : I, ⟪u i,y⟫ = h i
  · exact Eventually.of_forall fun _ _ => he
  have no : h ∈ {b : ι → ℝ | ∃ x ∈ X, x ∈ supportRegion u b ∧ ∀ i : I, ⟪u i,x⟫ = b i}ᶜ :=
    fun ⟨x,_,hx,ha⟩ => he ⟨x,hx,ha⟩
  filter_upwards [(isClosed_active_heights u I X hX).isOpen_compl.mem_nhds no, bound] with b hbad hb
  rintro ⟨x,hx,ha⟩
  exact (hbad ⟨x,hb hx,hx,ha⟩).elim

omit [DecidableEq ι] in
private theorem feasible_inward {n : ℕ} (u : ι → Space n) (b : ι → ℝ)
    {x v : Space n} (hx : x ∈ supportRegion u b)
    (hv : ∀ i, ⟪u i,x⟫ = b i → ⟪u i,v⟫ ≤ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x+t • v ∈ supportRegion u b := by
  apply eventually_all.2
  intro i
  by_cases he : ⟪u i,x⟫ = b i
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    rw [inner_add_right, real_inner_smul_right, he]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le (hv i he))
  · have H : ⟪u i,x⟫ < b i := lt_of_le_of_ne (hx i) he
    have hg : Continuous (fun t : ℝ => ⟪u i,x+t • v⟫) := by fun_prop
    have ht := (isOpen_Iio.preimage hg).mem_nhds (show (0 : ℝ) ∈ _ by simpa using H)
    filter_upwards [mem_nhdsWithin_of_mem_nhds ht] with t h
    exact le_of_lt h

/-- Every support direction at a perturbed point also supports any base point
sharing all the perturbed point's active inequalities. -/
theorem transfer_supporting_normal {n : ℕ} (u : ι → Space n) {b h : ι → ℝ}
    {x y : Space n} (hx : x ∈ supportRegion u b)
    (active : ∀ i, ⟪u i,x⟫ = b i → ⟪u i,y⟫ = h i) (v : Space n)
    (maximal : ∀ z ∈ supportRegion u b, ⟪v,z⟫ ≤ ⟪v,x⟫) :
    ∀ z ∈ supportRegion u h, ⟪v,z⟫ ≤ ⟪v,y⟫ := by
  intro z hz
  have hstep := feasible_inward u b hx (v := z-y) (fun i hi => by rw [inner_sub_right, active i hi]; exact sub_nonpos.mpr (hz i))
  obtain ⟨t,ht,hm⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and hstep).exists
  have H := maximal _ hm
  rw [inner_add_right, real_inner_smul_right, inner_sub_right, add_le_iff_nonpos_right] at H
  by_contra! hn
  exact (mul_pos ht (sub_pos.mpr hn)).not_ge H

/-- Normal cones of every sufficiently small half-space perturbation are
contained in normal cones of the base intersection. -/
theorem eventually_normal_cones_refine {n : ℕ} (u : ι → Space n) (h : ι → ℝ)
    (hh : ∀ i, 0 < h i) (hc : IsCompact (supportRegion u h)) :
    ∀ᶠ b in 𝓝 h, ∀ x ∈ supportRegion u b, ∃ y ∈ supportRegion u h, ∀ v : Space n,
      (∀ z ∈ supportRegion u b, ⟪v,z⟫ ≤ ⟪v,x⟫) → ∀ z ∈ supportRegion u h, ⟪v,z⟫ ≤ ⟪v,y⟫ := by
  classical
  filter_upwards [eventually_active_sets_refine u h hh hc] with b hb
  intro x hx
  let I := Finset.univ.filter (fun i => ⟪u i,x⟫ = b i)
  obtain ⟨y,hy,ha⟩ := hb I ⟨x,hx,fun i => (Finset.mem_filter.mp i.property).2⟩
  exact ⟨y,hy,transfer_supporting_normal u hx (fun i hi => ha ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)⟩

private theorem exposedFace_iff_maximal {n : ℕ} (K : Body n) {x : Space n} (hx : x ∈ K) (u : Space n) :
    x ∈ exposedFace K u ↔ ∀ z ∈ K, ⟪u,z⟫ ≤ ⟪u,x⟫ := by
  constructor
  · exact fun hu z hz => hu.2 ▸ le_support K (innerSL ℝ u) hz
  · intro H
    exact ⟨hx,le_antisymm (le_support K (innerSL ℝ u) hx) ((support_le K _).mpr H)⟩

/-- A normal in the interior of a polytopal normal cone may be tilted a
small distance away from any other normal exposing the same face. -/
private theorem eventually_tilt_normal {n : ℕ} (R : Body n) (hR : IsPolytope R) (u v x : Space n)
    (he : exposedFace R u = exposedFace R v) (hx : x ∈ exposedFace R u) :
    ∀ᶠ t : ℝ in 𝓝 0, x ∈ exposedFace R (u-t • v) := by
  classical
  obtain ⟨V,hV,hK⟩ := hR
  letI : Fintype V := hV.fintype
  have hxv : x ∈ exposedFace R v := he ▸ hx
  have hi : ∀ᶠ t : ℝ in 𝓝 0, ∀ w : V, ⟪u-t • v,w.val⟫ ≤ ⟪u-t • v,x⟫ := by
    apply eventually_all.2
    intro w
    have hw : w.val ∈ (R : Set _) := by rw [hK]; exact subset_convexHull ℝ V w.property
    have hu : ⟪u,w.val⟫ ≤ AFEquality.h R u := le_support R (innerSL ℝ u) hw
    rcases hu.eq_or_lt with hw' | hw'
    · have wv : w.val ∈ exposedFace R v := he ▸ show w.val ∈ exposedFace R u from ⟨hw,hw'⟩
      apply Eventually.of_forall
      intro t
      simp [inner_sub_left, real_inner_smul_left, hw', wv.2, hx.2, hxv.2]
    · have hf (z : Space n) : Continuous fun t : ℝ => ⟪u-t • v,z⟫ := by fun_prop
      have ht := (isOpen_lt (hf w.val) (hf x)).mem_nhds (show (0 : ℝ) ∈ _ by simp [hx.2, hw'])
      exact Eventually.mono ht fun _ h => le_of_lt h
  filter_upwards [hi] with t ht
  apply (exposedFace_iff_maximal R hx.1 _).2
  intro z hz
  have inc : V ⊆ {w | ⟪u-t • v,w⟫ ≤ ⟪u-t • v,x⟫} := fun w hw => ht ⟨w,hw⟩
  exact convexHull_min inc (convex_halfSpace_le (innerSL ℝ (u-t • v)).toLinearMap.isLinear _) (hK ▸ hz)

/-- If each normal cone of a polytope R is contained in a normal cone of K,
identical exposed faces of R imply identical exposed faces of K. -/
theorem face_equality_of_vertex_cones {n : ℕ} (R K : Body n) (hR : IsPolytope R)
    (hcones : ∀ x ∈ (R : Set (Space n)).extremePoints ℝ, ∃ y ∈ K, ∀ v : Space n, (∀ z ∈ R, ⟪v,z⟫ ≤ ⟪v,x⟫) → ∀ z ∈ K, ⟪v,z⟫ ≤ ⟪v,y⟫)
    (u v : Space n) (he : exposedFace R u = exposedFace R v) : exposedFace K u = exposedFace K v := by
  have inc (p q : Space n) (heq : exposedFace R p = exposedFace R q) : exposedFace K p ⊆ exposedFace K q := by
    have hF := isExposed_exposedFace R p
    obtain ⟨x,hvertex⟩ := (hF.isCompact R.isCompact).extremePoints_nonempty (exposedFace_nonempty R p)
    have hx := hvertex.1
    have hxq : x ∈ exposedFace R q := heq ▸ hx
    obtain ⟨y,hy,transfer⟩ := hcones x (hF.isExtreme.extremePoints_subset_extremePoints hvertex)
    have keep (w : Space n) (hw : x ∈ exposedFace R w) : y ∈ exposedFace K w :=
      (exposedFace_iff_maximal K hy w).2 (transfer w ((exposedFace_iff_maximal R hx.1 w).1 hw))
    have hyp := keep p hx
    have hyq := keep q hxq
    have ht := (eventually_tilt_normal R hR p q x heq hx).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    obtain ⟨t,ht,htx⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and ht).exists
    have hyt := (exposedFace_iff_maximal K hy _).1 (keep _ htx)
    intro z hz
    have hz' := hyt z hz.1
    simp only [inner_sub_left, real_inner_smul_left, hz.2, hyp.2, hyq.2] at hz'
    refine ⟨hz.1,le_antisymm (le_support K (innerSL ℝ q) hz.1) ?_⟩
    by_contra! H
    nlinarith only [hz',mul_pos ht (sub_pos.mpr H)]
  exact (inc u v he).antisymm (inc v u he.symm)

/-- The indices of the tight inequalities at a point. -/
noncomputable def activeSet {n : ℕ} (u : ι → Space n) (b : ι → ℝ) (x : Space n) : Finset ι :=
  Finset.univ.filter (fun i => ⟪u i,x⟫ = b i)

private theorem extreme_active_injective {n : ℕ} (u : ι → Space n) (b : ι → ℝ) (x : Space n)
    (hx : x ∈ (supportRegion u b).extremePoints ℝ) :
    Function.Injective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫) := by
  intro v w h
  have he : x = x+(v-w) := active_normals_separate_extreme u b hx (fun i hi => by
    have hj : i ∈ activeSet u b x := Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩
    have h' : ⟪u i,v⟫ = ⟪u i,w⟫ := congrFun h ⟨i,hj⟩
    rw [inner_add_right, inner_sub_right, h', sub_self, add_zero, hi])
  exact sub_eq_zero.mp (show v-w=0 by simpa using he.symm)

omit [Fintype ι] [DecidableEq ι] in
theorem convex_supportRegion {n : ℕ} (u : ι → Space n) (b : ι → ℝ) : Convex ℝ (supportRegion u b) := by
  intro x hx y hy a c ha hc hac i
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc
    _ ≤ a*b i + c*b i := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hc)
    _ = b i := by rw [←add_mul,hac,one_mul]

/-- A compact positive support presentation admits arbitrarily small generic
height changes that yield a polytopal refinement. The active normal
evaluations form a linear coordinate system at every vertex of the new body. -/
theorem exists_simple_refinement_of_supportRegion {n : ℕ} (K : Body n) (u : ι → Space n) (h : ι → ℝ)
    (hp : ∀ i, 0 < h i) (hK : (K : Set (Space n)) = supportRegion u h)
    {U : Set (ι → ℝ)} (hU : U ∈ 𝓝 h) :
    ∃ (b : ι → ℝ) (R : Body n), b ∈ U ∧ (R : Set (Space n)) = supportRegion u b ∧
      IsPolytope R ∧ (0 : Space n) ∈ interior (R : Set _) ∧
      (∀ x ∈ (R : Set (Space n)).extremePoints ℝ,
        Function.Bijective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫)) ∧
      ∀ s t : Space n, exposedFace R s = exposedFace R t → exposedFace K s = exposedFace K t := by
  classical
  have hd := MeasureTheory.Measure.dense_of_ae (μ := volume) (ae_independent_active_normals u)
  have hnear : ∀ᶠ b : ι → ℝ in 𝓝 h, ∀ i, 0 < b i ∧ b i < 2*h i := by
    apply eventually_all.2
    intro i
    have h1 : ∀ᶠ b : ι → ℝ in 𝓝 h, 0 < b i := (isOpen_lt continuous_const (continuous_apply i)).mem_nhds (hp i)
    have h2 : ∀ᶠ b : ι → ℝ in 𝓝 h, b i < 2*h i := (isOpen_lt (continuous_apply i) continuous_const).mem_nhds (by dsimp; linarith [hp i])
    exact h1.and h2
  have hc : IsCompact (supportRegion u h) := hK ▸ K.isCompact
  have hnormal := eventually_normal_cones_refine u h hp hc
  obtain ⟨b, hgood, hb, hbU, hcone⟩ := ((mem_closure_iff_frequently.mp (hd h)).and_eventually
    (hnear.and (Eventually.and hU hnormal))).exists
  have h0 : (0 : Space n) ∈ interior (supportRegion u b) := by
    apply mem_interior_iff_mem_nhds.mpr
    apply eventually_all.2
    intro i
    have H := (isOpen_lt (show Continuous (fun x : Space n => ⟪u i,x⟫) by fun_prop) continuous_const).mem_nhds
      (show (0:Space n) ∈ _ by simpa using (hb i).1)
    exact Eventually.mono H fun _ hx => le_of_lt hx
  have hcmp : IsCompact (supportRegion u b) := by
    apply (hc.image (show Continuous (fun x : Space n => (2:ℝ) • x) by fun_prop)).of_isClosed_subset (supportRegion_isClosed u b)
    intro x hx
    refine ⟨(2:ℝ)⁻¹ • x,?_,by simp [smul_smul]⟩
    intro i
    rw [real_inner_smul_right]
    linarith [hx i,(hb i).2]
  let R : Body n := ⟨_, convex_supportRegion u b, hcmp, ⟨0,interior_subset h0⟩⟩
  have hR : IsPolytope R := isPolytope_of_supportRegion R u b rfl
  refine ⟨b,R,hbU,rfl,hR,h0,?_,face_equality_of_vertex_cones R K hR ?_⟩
  · intro x hx
    exact ⟨extreme_active_injective u b x hx, hgood _ ⟨x,fun i => (Finset.mem_filter.mp i.property).2⟩⟩
  · intro x hx
    change ∃ y ∈ (K : Set _), ∀ v : Space n, (∀ z ∈ supportRegion u b, ⟪v,z⟫ ≤ ⟪v,x⟫) → ∀ z ∈ (K : Set _), ⟪v,z⟫ ≤ ⟪v,y⟫
    rw [hK]
    exact hcone x hx.1

/-- Every centered polytope has a centered simple refinement, with equality
of exposed faces on the refinement implying equality on the original polytope. -/
theorem exists_simple_refinement {n : ℕ} (K : Body (n+1)) (hK : IsPolytope K)
    (h0 : (0 : Space (n+1)) ∈ interior (K : Set _)) :
    ∃ (u : polytopeFaces K hK → Sphere (n+1)) (b : polytopeFaces K hK → ℝ) (R : Body (n+1)),
      (R : Set (Space (n+1))) = supportRegion (fun i => (u i).val) b ∧ IsPolytope R ∧
      (0 : Space (n+1)) ∈ interior (R : Set _) ∧
      (∀ x ∈ (R : Set (Space (n+1))).extremePoints ℝ,
        Function.Bijective (fun y : Space (n+1) => fun i : activeSet (fun j => (u j).val) b x => ⟪(u i).val,y⟫)) ∧
      ∀ s t : Space (n+1), exposedFace R s = exposedFace R t → exposedFace K s = exposedFace K t := by
  classical
  choose u hu using fun F : polytopeFaces K hK => exists_unitNormal_of_mem_polytopeFaces F.property
  have he := polytope_eq_iInter_face_halfspaces hK h0 u hu
  have hp (i) : 0 < AFEquality.h K (u i).val := by
    apply support_pos_of_zero_mem_interior h0
    intro hv
    have hnorm := mem_sphere_zero_iff_norm.mp (u i).property
    simp [hv] at hnorm
  have hr : (K : Set (Space (n+1))) = supportRegion (fun i => (u i).val) (fun i => AFEquality.h K (u i).val) := by
    ext; rw [he]; simp [supportRegion]
  obtain ⟨b,R,_,hm,hp,hc,hV,hF⟩ := exists_simple_refinement_of_supportRegion K _ _ hp hr (U := univ) Filter.univ_mem
  exact ⟨u,b,R,hm,hp,hc,hV,hF⟩

end AFEquality.FacetMatrix
