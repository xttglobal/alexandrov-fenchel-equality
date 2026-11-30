/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolytopeFormula

/-! Finite normal sets for the polarization of the polytopal first variation. -/

noncomputable section

namespace AFEquality

open Set MeasureTheory
open scoped RealInnerProductSpace Pointwise Topology

variable {n m : ℕ}

/-- Equality of two exposed faces of A forces equality of the corresponding faces of B. -/
def faceRefines (A B : Body n) : Prop :=
  ∀ u v : Space n, exposedFace A u = exposedFace A v → exposedFace B u = exposedFace B v

theorem faceRefines.refl (K : Body n) : faceRefines K K := fun _ _ h => h

theorem faceRefines.trans {K L P : Body n} (h : faceRefines K L) (g : faceRefines L P) :
    faceRefines K P := fun u v he => g u v (h u v he)

theorem faceRefines.left (K L : Body n) : faceRefines (K+L) K := by
  intro u v he
  have inc (p q : Space n) (h : exposedFace (K+L) p ⊆ exposedFace (K+L) q) :
      exposedFace K p ⊆ exposedFace K q :=
    ((Set.ext_iff.mp (faceNormalCone_add K L p) q).mp h).1
  exact (inc _ _ he.subset).antisymm (inc _ _ he.symm.subset)

theorem faceRefines.right (K L : Body n) : faceRefines (K+L) L :=
  add_comm L K ▸ faceRefines.left L K

theorem faceRefines.add {A K L : Body n} (hK : faceRefines A K) (hL : faceRefines A L) :
    faceRefines A (K+L) := by
  intro u v he
  rw [exposedFace_add,exposedFace_add,hK _ _ he,hL _ _ he]

theorem faceRefines.zero (A : Body n) : faceRefines A 0 := by
  have hz (u : Space n) : exposedFace 0 u = {0} := by
    ext x
    change (x ∈ ({0} : Set (Space n)) ∧ _ = _) ↔ x = 0
    exact ⟨fun h => h.1,fun he => ⟨he,by simp [he]⟩⟩
  exact fun _ _ _ => (hz _).trans (hz _).symm

theorem faceRefines.smul {A K : Body n} (h : faceRefines A K) {r : ℝ} (hr : 0 ≤ r) :
    faceRefines A (r • K) := by
  rcases hr.eq_or_lt with rfl | hr
  · have he : (0 : ℝ) • K = 0 := SetLike.ext' (Set.zero_smul_set K.nonempty)
    rw [he]
    exact faceRefines.zero A
  · intro u v he
    rw [exposedFace_smul_body K u hr, exposedFace_smul_body K v hr,h u v he]

theorem faceRefines.sum {ι : Type*} {A : Body n} (I : Finset ι) (C : ι → Body n)
    (hc : ∀ i ∈ I, faceRefines A (C i)) : faceRefines A (∑ i ∈ I, C i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using faceRefines.zero A
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hc _ (Finset.mem_insert_self ..)).add (ih fun i hi => hc _ (Finset.mem_insert_of_mem hi))

theorem faceRefines.summand {ι : Type*} [DecidableEq ι] (I : Finset ι) (C : ι → Body n) {i : ι}
    (hi : i ∈ I) : faceRefines (∑ j ∈ I, C j) (C i) := by
  rw [← Finset.add_sum_erase I C hi]
  exact faceRefines.left _ _

private theorem normal_nonzero (u : Sphere n) : u.val ≠ 0 :=
  fun h => by simpa [h] using mem_sphere_zero_iff_norm.mp u.property

/-- A face of positive intrinsic area has a unique outward unit normal. -/
theorem unitNormal_eq_of_face_area_ne_zero (K : Body (m+1)) {u v : Sphere (m+1)}
    (h₀ : (0 : Space (m+1)) ∈ interior (K : Set _))
    (hf : exposedFace K u.val = exposedFace K v.val) (ha : exposedFaceArea K u ≠ 0) : u = v := by
  have hu := support_pos_of_zero_mem_interior h₀ (normal_nonzero u)
  have hv := support_pos_of_zero_mem_interior h₀ (normal_nonzero v)
  let w := h K v.val • u.val - h K u.val • v.val
  by_contra hne
  have hw : w ≠ 0 := by
    intro he
    have heq := sub_eq_zero.mp he
    have hs := congrArg norm heq
    simp only [norm_smul,Real.norm_of_nonneg hu.le,Real.norm_of_nonneg hv.le,
      mem_sphere_zero_iff_norm.mp u.property,mem_sphere_zero_iff_norm.mp v.property,mul_one] at hs
    have heq' : h K u.val • u.val = h K u.val • v.val := hs ▸ heq
    exact hne (Subtype.ext (by
      simpa [smul_smul,hu.ne'] using congrArg (fun z : Space (m+1) => (h K u.val)⁻¹ • z) heq'))
  have hproper : (ℝ ∙ w)ᗮ ≠ ⊤ := by
    intro he
    have hm : w ∈ (ℝ ∙ w)ᗮ := he ▸ Submodule.mem_top
    exact hw (inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hm))
  have sub : facePyramid (exposedFace K u.val) ⊆ ((ℝ ∙ w)ᗮ : Submodule ℝ (Space (m+1))) := by
    rintro _ ⟨⟨t,a⟩,⟨_,ha⟩,rfl⟩
    apply Submodule.smul_mem
    have ha' : a ∈ exposedFace K v.val := hf ▸ ha
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    simp only [w,inner_sub_left,real_inner_smul_left,ha.2,ha'.2]
    ring
  have hz := measure_mono_null sub (Measure.addHaar_submodule volume _ hproper)
  have he := volume_facePyramid_eq_support_mul_area K u hu
  rw [measureReal_def,hz,ENNReal.toReal_zero] at he
  exact (div_ne_zero (mul_ne_zero hu.ne' ha) (by positivity)) he.symm

def faceRepresentative (A : Body n) (hA : IsPolytope A) (F : polytopeFaces A hA) : Sphere n :=
  (exists_unitNormal_of_mem_polytopeFaces F.property).choose

theorem faceRepresentative_spec (A : Body n) (hA : IsPolytope A) (F : polytopeFaces A hA) :
    F.val = exposedFace A (faceRepresentative A hA F).val :=
  (exists_unitNormal_of_mem_polytopeFaces F.property).choose_spec

def polytopeNormals (A : Body n) (hA : IsPolytope A) : Finset (Sphere n) := by
  classical
  exact Finset.univ.image (faceRepresentative A hA)

/-- Any nonzero area on a coarser polytope is captured by the representative list of A. -/
theorem mem_polytopeNormals_of_area_ne_zero (A B : Body (m+1)) (hA : IsPolytope A)
    (h₀ : (0 : Space (m+1)) ∈ interior (B : Set _)) (refines : faceRefines A B)
    (u : Sphere (m+1)) (ha : exposedFaceArea B u ≠ 0) : u ∈ polytopeNormals A hA := by
  classical
  let F : polytopeFaces A hA := ⟨exposedFace A u.val,mem_polytopeFaces.mpr ⟨u.val,normal_nonzero u,rfl⟩⟩
  have he := unitNormal_eq_of_face_area_ne_zero B h₀
    (refines _ _ (faceRepresentative_spec A hA F)) ha
  exact Finset.mem_image.mpr ⟨F,Finset.mem_univ _,he.symm⟩

/-- Reindex a face sum supplied by a pencil formula onto any fixed normal set that
represents every face of a common refinement. The integrand may vanish at additional normals. -/
theorem sum_faces_eq_sum_polytopeNormals {K A : Body (m+1)} (hK : IsPolytope K)
    (hA : IsPolytope A) (p : (F : polytopeFaces K hK) → Sphere (m+1))
    (hp : ∀ F, F.val = exposedFace K (p F).val) (f : Sphere (m+1) → ℝ)
    (hf : ∀ u, f u ≠ 0 → ∃ B : Body (m+1),
      (0 : Space (m+1)) ∈ interior (B : Set _) ∧ faceRefines K B ∧ faceRefines A B ∧
        exposedFaceArea B u ≠ 0) :
    ∑ F, f (p F) = ∑ u ∈ polytopeNormals A hA, f u := by
  classical
  let S := Finset.univ.image p
  let T := polytopeNormals A hA
  have inj : Function.Injective p := by
    intro i j he
    exact Subtype.ext ((hp i).trans ((congrArg (fun u : Sphere (m+1) => exposedFace K u.val) he).trans (hp j).symm))
  have hs : ∀ u, f u ≠ 0 → u ∈ S ∧ u ∈ T := by
    intro u h
    obtain ⟨B,h₀,rK,rA,ha⟩ := hf u h
    let F : polytopeFaces K hK := ⟨exposedFace K u.val,mem_polytopeFaces.mpr ⟨u.val,normal_nonzero u,rfl⟩⟩
    have he : u = p F := unitNormal_eq_of_face_area_ne_zero B h₀ (rK _ _ (hp F)) ha
    exact ⟨Finset.mem_image.mpr ⟨F,Finset.mem_univ _,he.symm⟩,mem_polytopeNormals_of_area_ne_zero _ _ hA h₀ rA u ha⟩
  calc
    _ = ∑ u ∈ S, f u := (Finset.sum_image (fun i _ j _ e => inj e)).symm
    _ = ∑ u ∈ S ∩ T, f u := (Finset.sum_subset Finset.inter_subset_left (by
      intro u hu hn
      by_contra h
      exact hn (Finset.mem_inter.mpr (hs u h)))).symm
    _ = _ := Finset.sum_subset Finset.inter_subset_right (by
      intro u hu hn
      by_contra h
      exact hn (Finset.mem_inter.mpr (hs u h)))

theorem bodyVolume_le_add (K L : Body n) : bodyVolume K ≤ bodyVolume (K+L) := by
  obtain ⟨x,hx⟩ := L.nonempty
  rw [← bodyVolume_add_point K x]
  exact measureReal_mono (show (K+pointBody x : Body n) ≤ K+L by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    obtain rfl : b = x := hb
    exact Set.add_mem_add ha hx) (K+L).isCompact.measure_ne_top

theorem volumeDifferences_eq_zero_of_sum_null (D : List (Body n)) (K : Body n)
    (hz : bodyVolume (K+D.sum) = 0) : volumeDifferences D K = 0 := by
  induction D generalizing K with
  | nil => simpa [volumeDifferences] using hz
  | cons a s ih =>
    change volumeDifferences s (K+a) - volumeDifferences s K = 0
    have big : bodyVolume (K+a+s.sum) = 0 := by simpa [add_assoc] using hz
    have small := bodyVolume_le_add (K+s.sum) a
    rw [add_right_comm,big] at small
    rw [ih _ big,ih _ (small.antisymm ENNReal.toReal_nonneg),sub_self]

/-- Polarization vanishes when the total Minkowski sum has zero ambient volume. -/
theorem mixedVolume_eq_zero_of_sum_null (D : Fin n → Body n) (hz : bodyVolume (∑ i, D i) = 0) :
    mixedVolume D = 0 := by
  have hn : bodyVolume (0+(List.ofFn D).sum) = 0 := by simpa [Fin.sum_ofFn] using hz
  simp [mixedVolume, volumeDifferences_eq_zero_of_sum_null _ _ hn]

@[simp] theorem projectedFace_zero (u : Sphere (m+1)) : projectedFace 0 u = 0 := by
  apply SetLike.coe_injective
  ext x
  change (∃ a ∈ exposedFace (0 : Body (m+1)) u.val, _ = x) ↔ x = 0
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain rfl : a = 0 := ha.1
    exact map_zero _
  · rintro rfl
    exact ⟨0,⟨rfl,by simp⟩,map_zero _⟩

theorem projectedFace_sum {ι : Type*} (I : Finset ι) (C : ι → Body (m+1)) (u : Sphere (m+1)) :
    projectedFace (∑ i ∈ I, C i) u = ∑ i ∈ I, projectedFace (C i) u := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,projectedFace_add,ih]

/-- The lower-dimensional mixed face weights are supported on a fixed finite normal set.
The full-dimensional summand Q can be chosen before the test body. -/
theorem mixed_face_weight_supported (Q : Body (m+1)) (C : Fin m → Body (m+1))
    (hA : IsPolytope (Q + ∑ i, C i)) (h₀ : (0 : Space (m+1)) ∈ interior ((Q + ∑ i, C i : Body (m+1)) : Set _))
    (u : Sphere (m+1)) (hw : mixedVolume (fun i => projectedFace (C i) u) ≠ 0) :
    u ∈ polytopeNormals (Q + ∑ i, C i) hA := by
  apply mem_polytopeNormals_of_area_ne_zero _ _ hA h₀ (faceRefines.refl _) u
  intro hz
  apply hw
  apply mixedVolume_eq_zero_of_sum_null
  have hle := bodyVolume_le_add (projectedFace (∑ i, C i) u) (projectedFace Q u)
  rw [add_comm (projectedFace (∑ i, C i) u) (projectedFace Q u),← projectedFace_add,
    projectedFace_volume (Q + ∑ i, C i) u,hz,projectedFace_sum] at hle
  exact hle.antisymm ENNReal.toReal_nonneg

/-- Assemble finite nonnegative weights on directions into a finite Borel measure,
with its integral against the support function of each convex body. -/
theorem finiteMeasure_of_face_weights (S : Finset (Sphere n)) (w : Sphere n → ℝ)
    (hw : ∀ u ∈ S, 0 ≤ w u) :
    ∃ μ : FiniteMeasure (Sphere n), ∀ P : Body n,
      ∫ u, sphereSupport P u ∂μ = ∑ u ∈ S, h P u.val * w u := by
  classical
  let α (u : Sphere n) := Real.toNNReal (w u)
  let atom (u : Sphere n) : FiniteMeasure (Sphere n) := α u • ⟨Measure.dirac u,inferInstance⟩
  refine ⟨∑ u ∈ S, atom u,fun P => ?_⟩
  rw [FiniteMeasure.toMeasure_sum]
  have hint (u : Sphere n) : Integrable (sphereSupport P) (atom u : Measure _) := by
    exact (integrable_dirac (by simp)).smul_measure_nnreal
  rw [integral_finsetSum_measure (fun u _ => hint u)]
  apply Finset.sum_congr rfl
  intro u hu
  change (∫ v, sphereSupport P v ∂(α u • Measure.dirac u)) = _
  rw [integral_smul_nnreal_measure,integral_dirac]
  change (Real.toNNReal (w u) : ℝ) * h P u.val = _
  rw [Real.coe_toNNReal _ (hw u hu),mul_comm]

/-- A shrinking copy of a fixed compact body converges to the singleton at the origin. -/
theorem tendsto_smul_body_zero (Q : Body n) :
    Filter.Tendsto (fun t : ℝ => t • Q) (𝓝 0) (𝓝 0) := by
  obtain ⟨R,hR,hb⟩ := Q.isBounded.exists_pos_norm_le
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hε hR)] with t ht
  have ht' : ‖t‖ < ε/R := by simpa [Real.norm_eq_abs,Metric.mem_ball] using ht
  have hlt := (lt_div_iff₀ hR).mp ht'
  apply lt_of_le_of_lt _ hlt
  apply Metric.hausdorffDist_le_of_mem_dist (mul_nonneg (norm_nonneg _) hR.le)
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨0,rfl,?_⟩
    simpa [dist_zero_right,norm_smul] using mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg t)
  · intro y hy
    obtain rfl : y = 0 := hy
    obtain ⟨x,hx⟩ := Q.nonempty
    refine ⟨t • x,Set.smul_mem_smul_set hx,?_⟩
    simpa [dist_zero_left,norm_smul] using mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg t)

private theorem continuous_volumeDifferences_base (D : List (Body n)) :
    Continuous (volumeDifferences D) := by
  induction D with
  | nil => exact continuous_bodyVolume n
  | cons a s ih =>
    exact (ih.comp ((continuous_body_add n).comp (continuous_id.prodMk (continuous_const (y := a))))).sub ih

/-- If the polarized increment of P has a common value on positive multiples of an
auxiliary base Q, the same value is the factorial-normalized polarization at zero. -/
theorem remove_auxiliary_base (Q P : Body (m+1)) (C : Fin m → Body (m+1)) (value : ℝ)
    (h : ∀ t : ℝ, 0 < t → volumeDifferences (List.ofFn C) (t • Q + P) -
      volumeDifferences (List.ofFn C) (t • Q) = value) :
    ((m+1).factorial : ℝ) * mixedVolume (Fin.cons P C) = value := by
  let F (B : Body (m+1)) := volumeDifferences (List.ofFn C) (B+P) - volumeDifferences (List.ofFn C) B
  have hc : Continuous F := (continuous_volumeDifferences_base _).comp
    ((continuous_body_add _).comp (continuous_id.prodMk continuous_const)) |>.sub
      (continuous_volumeDifferences_base _)
  have lim := hc.continuousAt.tendsto.comp ((tendsto_smul_body_zero Q).mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  have eqv : F 0 = value := tendsto_nhds_unique lim
    (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht using (h t ht).symm))
  unfold mixedVolume
  rw [List.ofFn_cons]
  change _ * (F 0 / _) = value
  rw [eqv]
  field_simp

end AFEquality
