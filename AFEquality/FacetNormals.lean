/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SupportDetermination

noncomputable section
namespace AFEquality.FacetMatrix
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

/-- Every normal exposes the same face of a point body. -/
theorem faceRefines_pointBody {n : ℕ} (K : Body n) (x : Space n) :
    faceRefines K (pointBody x) := by
  have face (v : Space n) : exposedFace (pointBody x) v = {x} := by
    ext y
    change (y ∈ ({x} : Set _) ∧ _) ↔ y ∈ ({x} : Set _)
    exact ⟨And.left,fun h => ⟨h,by rw [show y = x from h,h_point]⟩⟩
  intro v w _
  rw [face,face]

private theorem boundary_of_exposed {n : ℕ} (K : Body n) (v x : Space n)
    (hpos : 0 < h K v) (hx : x ∈ exposedFace K v) : x ∈ frontier (K : Set _) := by
  refine ⟨subset_closure hx.1, ?_⟩
  intro hi
  have H : Continuous (fun t : ℝ => t • x) := by fun_prop
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝[>] 1) (𝓝 x) := by
    simpa using ((H.tendsto 1).mono_left (show 𝓝[>] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds))
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
  obtain ⟨t,ht1,htx⟩ := (ev.and (ht.eventually (mem_interior_iff_mem_nhds.mp hi))).exists
  have hle := le_support K (innerSL ℝ v) htx
  change ⟪v,t • x⟫ ≤ h K v at hle
  rw [real_inner_smul_right,hx.2] at hle
  linarith [mul_lt_mul_of_pos_right ht1 hpos]

/-- A positive-area facet of a body presented as an intersection of
finitely many halfspaces has one of the listed outward unit normals.
Redundant halfspaces and repeated labels are allowed. -/
theorem positive_facet_normal_in_range {n : ℕ} {ι : Type*} [Fintype ι]
    (K : Body (n+1)) (u : ι → Sphere (n+1)) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion (fun i => (u i).val) b)
    (h0 : (0 : Space (n+1)) ∈ interior (K : Set _)) (v : Sphere (n+1))
    (hv : exposedFaceArea K v ≠ 0) : ∃ i, u i = v ∧ h K (u i).val = b i := by
  classical
  let T := {i : ι // h K (u i).val = b i}
  let P := facePyramid (exposedFace K v.val)
  let Q := fun i : T => facePyramid (exposedFace K (u i).val)
  have pos (w : Sphere (n+1)) : 0 < h K w.val :=
    support_pos_of_zero_mem_interior h0 (fun h => by simpa [h] using mem_sphere_zero_iff_norm.mp w.property)
  have cover : P ⊆ ⋃ i : T, P ∩ Q i := by
    intro y hy
    obtain ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩ := hy
    have ex : ∃ i, ⟪(u i).val,x⟫ = b i := by
      by_contra! hall
      apply (boundary_of_exposed K v.val x (pos v) hx).2
      rw [he]
      apply mem_interior_iff_mem_nhds.mpr
      apply eventually_all.2
      intro i
      have strict : ⟪(u i).val,x⟫ < b i :=
        lt_of_le_of_ne ((he ▸ hx.1 : x ∈ supportRegion (fun i => (u i).val) b) i) (hall i)
      have H : ∀ᶠ y in 𝓝 x, ⟪(u i).val,y⟫ < b i :=
        (isOpen_lt (show Continuous (fun y => ⟪(u i).val,y⟫) by fun_prop) continuous_const).mem_nhds strict
      exact H.mono fun _ hy => hy.le
    obtain ⟨i,hi⟩ := ex
    have hp : h K (u i).val = b i := le_antisymm
      ((support_le K _).mpr fun z hz => (he ▸ hz : z ∈ supportRegion (fun i => (u i).val) b) i)
      (hi ▸ le_support K (innerSL ℝ (u i).val) hx.1)
    refine mem_iUnion.mpr ⟨⟨i,hp⟩, ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩, ?_⟩
    exact ⟨⟨t,x⟩,⟨ht,⟨hx.1,hi.trans hp.symm⟩⟩,rfl⟩
  by_contra hbad
  have null (i : T) : volume (P ∩ Q i) = 0 :=
    aeDisjoint_facePyramids (pos v) (pos (u i)) fun eq =>
      hbad ⟨i,(unitNormal_eq_of_face_area_ne_zero K h0 eq hv).symm,i.property⟩
  have zero := measure_mono_null cover (measure_iUnion_null null)
  have hh := volume_facePyramid_eq_support_mul_area K v (pos v)
  change volume P = 0 at zero
  change volume.real P = _ at hh
  rw [measureReal_def,zero,ENNReal.toReal_zero] at hh
  exact (div_ne_zero (mul_ne_zero (pos v).ne' hv) (by positivity)) hh.symm

end AFEquality.FacetMatrix
