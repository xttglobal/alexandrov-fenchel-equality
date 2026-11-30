/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FacetWeightsAll
import AFEquality.HomogeneousAtoms

/-! The possible positive face normals of a triangle and of one of its edges. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped RealInnerProductSpace

def generatorHull (V : Set (Space 2)) (fin : V.Finite) (ne : V.Nonempty) : Body 2 :=
  ⟨convexHull ℝ V,convex_convexHull _ _,fin.isCompact_convexHull ℝ,ne.mono (subset_convexHull ..)⟩

def triangle (a b : Space 2) : Body 2 :=
  generatorHull {0,a,b} (((finite_singleton b).insert a).insert 0) ⟨0,by simp⟩

def triangleEdge (a b : Space 2) : Body 2 :=
  generatorHull {a,b} ((finite_singleton b).insert a) ⟨a,by simp⟩

theorem triangle_poly (a b : Space 2) : IsPolytope (triangle a b) :=
  ⟨{0,a,b},((finite_singleton b).insert a).insert 0,rfl⟩

theorem triangleEdge_poly (a b : Space 2) : IsPolytope (triangleEdge a b) :=
  ⟨{a,b},(finite_singleton b).insert a,rfl⟩

theorem triangleEdge_subset (a b : Space 2) :
    (triangleEdge a b : Set (Space 2)) ⊆ (triangle a b : Set (Space 2)) := convexHull_mono (subset_insert _ _)

private theorem two_top_vertices {K : Body 2} {V : Set (Space 2)} (fin : V.Finite)
    (hV : (K : Set _) = convexHull ℝ V) (w : Sphere 2) (pos : bodyVolume (projectedFace K w) ≠ 0) :
    ∃ a ∈ V ∩ exposedFace K w.val, ∃ b ∈ V ∩ exposedFace K w.val, a ≠ b := by
  classical
  let F := V ∩ exposedFace K w.val
  have face : exposedFace K w.val = convexHull ℝ F := exposedFace_eq_convexHull_generators fin hV _
  have ne : F.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,convexHull_empty] at face
    exact (exposedFace_nonempty K w.val).ne_empty face
  obtain ⟨a,ha⟩ := ne
  refine ⟨a,ha,?_⟩
  by_contra! all
  have singleton : F = {a} := by
    apply subset_antisymm
    · exact fun z hz => (all z hz).symm
    · exact singleton_subset_iff.mpr ha
  rw [singleton,convexHull_singleton] at face
  have pface : projectedFace K w = pointBody (tangentCoordinates w a) := by
    apply SetLike.coe_injective
    rw [coe_projectedFace_eq_image_tangentCoordinates,face,image_singleton]
    rfl
  apply pos
  rw [pface]
  simp [bodyVolume,pointBody,measureReal_def]

private theorem direction_nonzero (w : Sphere 2) : w.val ≠ 0 := by
  have one := mem_sphere_zero_iff_norm.mp w.property
  rintro eq
  simp [eq] at one

/-- In dual coordinates adapted to the two edges incident at the origin, the three possible
outward normal rays are the coordinate rays and the negative diagonal. -/
theorem triangle_normal_rays (a b u v : Space 2)
    (coords : ∀ x : Space 2, x = (-⟪x,a⟫) • u + (-⟪x,b⟫) • v)
    (w : Sphere 2) (pos : bodyVolume (projectedFace (triangle a b) w) ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (w.val = t • u ∨ w.val = t • v ∨ w.val = t • (-(u+v))) := by
  let K := triangle a b
  let h₀ := h K w.val
  obtain ⟨f,⟨hf,hfe⟩,g,⟨hg,hge⟩,ne⟩ := two_top_vertices
    (K:=K) (V:={0,a,b}) (((finite_singleton b).insert a).insert 0) rfl w pos
  have upper (x : Space 2) (hx : x ∈ ({0,a,b} : Set _)) : ⟪w.val,x⟫ ≤ h₀ :=
    le_support K (innerSL ℝ w.val) (subset_convexHull ℝ _ hx)
  have hz : 0 ≤ h₀ := by simpa using upper 0 (by simp)
  have ha := upper a (by simp)
  have hb := upper b (by simp)
  have eqf : ⟪w.val,f⟫ = h₀ := hfe.2
  have eqg : ⟪w.val,g⟫ = h₀ := hge.2
  have ties : (h₀ = 0 ∧ ⟪w.val,a⟫ = h₀) ∨ (h₀ = 0 ∧ ⟪w.val,b⟫ = h₀) ∨
      (⟪w.val,a⟫ = h₀ ∧ ⟪w.val,b⟫ = h₀) := by
    simp only [mem_insert_iff,mem_singleton_iff] at hf hg
    rcases hf with hf | hf | hf <;> rcases hg with hg | hg | hg <;>
      rw [hf] at eqf <;> rw [hg] at eqg <;> rw [hf,hg] at ne
    all_goals try simp only [inner_zero_right] at eqf eqg
    all_goals first
      | exact False.elim (ne rfl)
      | exact Or.inl ⟨eqf.symm,eqg⟩
      | exact Or.inl ⟨eqg.symm,eqf⟩
      | exact Or.inr (Or.inl ⟨eqf.symm,eqg⟩)
      | exact Or.inr (Or.inl ⟨eqg.symm,eqf⟩)
      | exact Or.inr (Or.inr ⟨eqf,eqg⟩)
      | exact Or.inr (Or.inr ⟨eqg,eqf⟩)
  have rep := coords w.val
  have nz := direction_nonzero w
  rcases ties with ⟨h,e⟩ | ⟨h,e⟩ | ⟨ea,eb⟩
  · rw [e,h,neg_zero,zero_smul,zero_add] at rep
    have ne : ⟪w.val,b⟫ ≠ 0 := fun z => nz (by simpa [z] using rep)
    exact ⟨_,neg_pos.mpr (lt_of_le_of_ne (h ▸ hb) ne),Or.inr (Or.inl rep)⟩
  · rw [e,h,neg_zero,zero_smul,add_zero] at rep
    have ne : ⟪w.val,a⟫ ≠ 0 := fun z => nz (by simpa [z] using rep)
    exact ⟨_,neg_pos.mpr (lt_of_le_of_ne (h ▸ ha) ne),Or.inl rep⟩
  · rw [ea,eb,← smul_add,neg_smul,← smul_neg] at rep
    have ne : h₀ ≠ 0 := fun z => nz (by simpa [z] using rep)
    exact ⟨_,lt_of_le_of_ne hz (Ne.symm ne),Or.inr (Or.inr rep)⟩

theorem triangleEdge_normal_rays (a b u v : Space 2)
    (coords : ∀ x : Space 2, x = (-⟪x,a⟫) • u + (-⟪x,b⟫) • v)
    (w : Sphere 2) (pos : bodyVolume (projectedFace (triangleEdge a b) w) ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (w.val = t • (u+v) ∨ w.val = t • (-(u+v))) := by
  obtain ⟨f,⟨hf,hfe⟩,g,⟨hg,hge⟩,ne⟩ := two_top_vertices
    (K:=triangleEdge a b) (V:={a,b}) ((finite_singleton b).insert a) rfl w pos
  have ea : ⟪w.val,f⟫ = h (triangleEdge a b) w.val := hfe.2
  have eb : ⟪w.val,g⟫ = h (triangleEdge a b) w.val := hge.2
  have eq : ⟪w.val,a⟫ = ⟪w.val,b⟫ := by
    simp only [mem_insert_iff,mem_singleton_iff] at hf hg
    rcases hf with hf | hf <;> rcases hg with hg | hg <;>
      rw [hf] at ea <;> rw [hg] at eb <;> rw [hf,hg] at ne
    all_goals first | exact False.elim (ne rfl) | exact ea.trans eb.symm | exact eb.trans ea.symm
  have rep := coords w.val
  rw [eq,← smul_add] at rep
  have ne : ⟪w.val,b⟫ ≠ 0 := fun z => direction_nonzero w (by simpa [z] using rep)
  rcases lt_or_gt_of_ne ne with hl | hg
  · exact ⟨_,neg_pos.mpr hl,Or.inl rep⟩
  · exact ⟨_,hg,Or.inr (rep.trans ((neg_smul _ _).trans (smul_neg _ _).symm))⟩

/-- The triangle and its bottom edge expose exactly the same segment at every normal where
the two nonzero vertices have the same strictly positive height. -/
theorem triangle_shared_projectedFace (a b : Space 2) (w : Sphere 2)
    (e : ⟪w.val,a⟫ = ⟪w.val,b⟫) (p : 0 < ⟪w.val,a⟫) :
    projectedFace (triangle a b) w = projectedFace (triangleEdge a b) w := by
  classical
  let V : Set (Space 2) := {0,a,b}
  let W : Set (Space 2) := {a,b}
  have tri : (triangle a b : Set (Space 2)) = convexHull ℝ V := rfl
  have edge : (triangleEdge a b : Set (Space 2)) = convexHull ℝ W := rfl
  have inK (z : Space 2) (hz : z ∈ V) : z ∈ triangle a b := subset_convexHull ℝ V hz
  have inE (z : Space 2) (hz : z ∈ W) : z ∈ triangleEdge a b := subset_convexHull ℝ W hz
  have upper : ∀ z ∈ (triangle a b : Set (Space 2)), ⟪w.val,z⟫ ≤ ⟪w.val,a⟫ := by
    apply convexHull_min (t := {z | (innerSL ℝ w.val) z ≤ ⟪w.val,a⟫}) _
      (convex_halfSpace_le (innerSL ℝ w.val).toLinearMap.isLinear _)
    intro z hz
    change ⟪w.val,z⟫ ≤ ⟪w.val,a⟫
    rcases hz with h | h | h
    · rw [h,inner_zero_right]; exact p.le
    · rw [h]
    · rw [show z = b from h]; exact e.ge
  have ht : h (triangle a b) w.val = ⟪w.val,a⟫ := le_antisymm
    ((support_le _ _).mpr upper) (le_support _ (innerSL ℝ w.val) (inK a (by simp [V])))
  have he : h (triangleEdge a b) w.val = ⟪w.val,a⟫ := le_antisymm
    ((support_le _ _).mpr fun z hz => upper z (triangleEdge_subset a b hz))
    (le_support _ (innerSL ℝ w.val) (inE a (by simp [W])))
  have et : V ∩ exposedFace (triangle a b) w.val = W := by
    ext z
    constructor
    · rintro ⟨hz,_,eq⟩
      rcases hz with h | h
      · subst z
        rw [inner_zero_right,ht] at eq
        exact (p.ne' eq.symm).elim
      · exact h
    · intro hz
      have hv : z ∈ V := Or.inr hz
      refine ⟨hv,inK z hv,?_⟩
      rw [ht]
      rcases hz with rfl | h
      · rfl
      · obtain rfl : z = b := h; exact e.symm
  have ee : W ∩ exposedFace (triangleEdge a b) w.val = W := by
    apply inter_eq_left.mpr
    intro z hz
    refine ⟨inE z hz,?_⟩
    rw [he]
    rcases hz with rfl | h
    · rfl
    · obtain rfl : z = b := h; exact e.symm
  have fv : V.Finite := ((finite_singleton b).insert a).insert 0
  have fw : W.Finite := (finite_singleton b).insert a
  have tf := (exposedFace_eq_convexHull_generators fv tri w.val).trans (congrArg (convexHull ℝ) et)
  have ef := (exposedFace_eq_convexHull_generators fw edge w.val).trans (congrArg (convexHull ℝ) ee)
  apply SetLike.coe_injective
  rw [coe_projectedFace_eq_image_tangentCoordinates,coe_projectedFace_eq_image_tangentCoordinates,tf,ef]

end AFEquality.SubspaceProduct
