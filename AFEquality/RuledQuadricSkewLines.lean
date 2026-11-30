/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledQuadricSplitForm

/-! Passage from skew affine lines in three-space to the homogeneous
determinant quadric, without using the classification of real affine quadrics. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Module

def affineLine (a d : Space 3) := {y | ∃ t : ℝ, y=a+t • d}

private def liftLine (a d : Space 3) : (ℝ × ℝ) →ₗ[ℝ] Homogeneous where
  toFun p := (p.1 • d+p.2 • a,p.2)
  map_add' p q := by
    refine Prod.ext ?_ rfl
    simp only [Prod.fst_add,Prod.snd_add,add_smul]
    abel
  map_smul' t p := by
    refine Prod.ext ?_ rfl
    simp [smul_add,smul_smul]

def projectiveLine (a d : Space 3) := LinearMap.range (liftLine a d)

theorem projectiveLine_rank (a : Space 3) {d : Space 3} (nz : d ≠ 0) :
    finrank ℝ (projectiveLine a d)=2 := by
  have inj : Function.Injective (liftLine a d) := by
    rintro ⟨s,t⟩ ⟨u,v⟩ eq
    have e : t=v := congrArg Prod.snd eq
    subst v
    have e : s • d+t • a=u • d+t • a := congrArg Prod.fst eq
    exact Prod.ext (smul_left_injective ℝ nz (add_right_cancel e)) rfl
  rw [projectiveLine,LinearMap.finrank_range_of_inj inj,finrank_prod]
  simp

theorem mem_projectiveLine_iff (a d y : Space 3) :
    (y,1) ∈ projectiveLine a d ↔ y ∈ affineLine a d := by
  constructor
  · rintro ⟨⟨s,t⟩,h⟩
    have eq : t=1 := congrArg Prod.snd h
    have p : s • d+t • a=y := congrArg Prod.fst h
    exact ⟨s,by simpa [eq,add_comm] using p.symm⟩
  · rintro ⟨s,rfl⟩
    exact ⟨(s,1),Prod.ext (by simp [liftLine,add_comm]) rfl⟩

theorem complementary_of_skew {a b d e : Space 3} (nd : d ≠ 0) (ne : e ≠ 0)
    (parallel : Disjoint (ℝ ∙ d) (ℝ ∙ e)) (apart : Disjoint (affineLine a d) (affineLine b e)) :
    IsCompl (projectiveLine a d) (projectiveLine b e) := by
  let U := projectiveLine a d
  let V := projectiveLine b e
  have dis : Disjoint U V := by
    apply Submodule.disjoint_def.mpr
    intro p hp hq
    obtain ⟨⟨s,t⟩,h⟩ := hp
    obtain ⟨⟨s',t'⟩,h'⟩ := hq
    have b₁ : t=p.2 := congrArg Prod.snd h
    have b₂ : t'=p.2 := congrArg Prod.snd h'
    have a₁ : s • d+t • a=p.1 := congrArg Prod.fst h
    have a₂ : s' • e+t' • b=p.1 := congrArg Prod.fst h'
    by_cases zero : p.2=0
    · have l : p.1 ∈ ℝ ∙ d := Submodule.mem_span_singleton.mpr ⟨s,by simpa [b₁,zero] using a₁⟩
      have r : p.1 ∈ ℝ ∙ e := Submodule.mem_span_singleton.mpr ⟨s',by simpa [b₂,zero] using a₂⟩
      exact Prod.ext (Submodule.disjoint_def.mp parallel p.1 l r) zero
    · have norm (a d : Space 3) (s t : ℝ) (eq : s • d+t • a=p.1) (bt : t=p.2) :
          p.2⁻¹ • p.1 ∈ affineLine a d := by
        refine ⟨p.2⁻¹*s,?_⟩
        rw [← eq,smul_add,smul_smul,smul_smul,bt,inv_mul_cancel₀ zero,one_smul,add_comm]
      exact (Set.disjoint_left.mp apart (norm a d s t a₁ b₁) (norm b e s' t' a₂ b₂)).elim
  refine ⟨dis,codisjoint_iff.mpr ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  have sum := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [dis.eq_bot,finrank_bot,add_zero,projectiveLine_rank a nd,projectiveLine_rank b ne] at sum
  simpa [Homogeneous,finrank_prod,finrank_euclideanSpace_fin] using sum

/-- Every common affine transversal of three pairwise skew lines lies in a
single nonsingular projective quadric in determinant coordinates. -/
theorem quadric_of_three_skew (a d : Fin 3 → Space 3) (nz : ∀ i, d i ≠ 0)
    (np : ∀ i j, i ≠ j → Disjoint (ℝ ∙ d i) (ℝ ∙ d j))
    (skew : ∀ i j, i ≠ j → Disjoint (affineLine (a i) (d i)) (affineLine (a j) (d j))) :
    ∃ M : Transformation, (∀ i x, x ∈ affineLine (a i) (d i) → splitForm (M (x,1))=0) ∧
      ∀ b e : Space 3, e ≠ 0 → (∀ i, (affineLine b e ∩ affineLine (a i) (d i)).Nonempty) →
        ∀ x ∈ affineLine b e, splitForm (M (x,1))=0 := by
  have comp (i j : Fin 3) (h : i ≠ j) :=
    complementary_of_skew (nz i) (nz j) (np i j h) (skew i j h)
  obtain ⟨M,three,all⟩ := split_form_of_skew (comp 0 1 (by decide)) (comp 0 2 (by decide))
    (comp 1 2 (by decide)) (projectiveLine_rank _ (nz 2))
  refine ⟨M,?_,?_⟩
  · intro i x hx
    apply three
    have h := (mem_projectiveLine_iff _ _ _).mpr hx
    fin_cases i
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · intro b e en hit x hx
    have meet (j : Fin 3) : ∃ p ∈ projectiveLine b e, p ∈ projectiveLine (a j) (d j) ∧ p ≠ 0 := by
      obtain ⟨y,hy,hy'⟩ := hit j
      exact ⟨(y,1),(mem_projectiveLine_iff ..).mpr hy,(mem_projectiveLine_iff ..).mpr hy',
        fun h => one_ne_zero (congrArg Prod.snd h)⟩
    exact all _ (projectiveLine_rank _ en) (meet 0) (meet 1) (meet 2) _ ((mem_projectiveLine_iff ..).mpr hx)

end AFEquality.RuledQuadric

