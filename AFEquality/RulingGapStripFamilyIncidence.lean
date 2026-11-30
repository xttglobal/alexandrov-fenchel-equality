/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapStripFamilyPolynomial

/-! Incidence of the lines in a strip family. On a transformed split quadric,
three concurrent intersections bounding a triangle are collinear. This
forces two distinct double rulings crossing the same odd line to be disjoint. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Module Parabolic

private def positiveCoordinates : Homogeneous →ₗ[ℝ] ℝ×ℝ where
  toFun p := (p.2+p.1 2,p.1 0-p.1 1)
  map_add' _ _ := by ext <;> simp [PiLp.add_apply] <;> ring
  map_smul' _ _ := by ext <;> simp [PiLp.smul_apply] <;> ring

private theorem zero_of_positive_coordinates {p : Homogeneous} (zero : splitForm p=0)
    (probe : positiveCoordinates p=0) : p=0 := by
  have h₁ : p.2+p.1 2=0 := congrArg Prod.fst probe
  have h₂ : p.1 0-p.1 1=0 := congrArg Prod.snd probe
  change p.2*p.1 2-p.1 0*p.1 1=0 at zero
  have z : p.1 2=0 := by nlinarith [sq_nonneg (p.1 1),sq_nonneg (p.1 2),congrArg (fun s : ℝ => s*p.1 2) h₁,congrArg (fun s : ℝ => s*p.1 1) h₂]
  have y : p.1 1=0 := by rw [z,mul_zero,zero_sub,neg_eq_zero] at zero; rcases mul_eq_zero.mp zero with e|e <;> linarith
  apply Prod.ext
  · ext j
    fin_cases j <;> simp <;> linarith
  · change p.2=0; linarith

private def triangleFrame (A B C : Homogeneous) : (ℝ×(ℝ×ℝ)) →ₗ[ℝ] Homogeneous where
  toFun p := p.1 • A+p.2.1 • B+p.2.2 • C
  map_add' _ _ := by simp [add_smul]; abel
  map_smul' _ _ := by simp [smul_add,smul_smul]

private theorem split_on_three {A B C : Homogeneous} (a b c : ℝ) (za : splitForm A=0)
    (zb : splitForm B=0) (zc : splitForm C=0) (ab : splitForm (A+B)=0)
    (ac : splitForm (A+C)=0) (bc : splitForm (B+C)=0) : splitForm (a • A+b • B+c • C)=0 := by
  simp only [splitForm,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at *
  linear_combination (a^2-a*b-a*c)*za+(b^2-a*b-b*c)*zb+(c^2-a*c-b*c)*zc+a*b*ab+a*c*ac+b*c*bc

private theorem triangle_relation (M : Transformation) (A B C : Homogeneous)
    (a : splitForm (M A)=0) (b : splitForm (M B)=0) (c : splitForm (M C)=0)
    (ab : splitForm (M A+M B)=0) (ac : splitForm (M A+M C)=0) (bc : splitForm (M B+M C)=0) :
    ∃ v : ℝ×(ℝ×ℝ), v≠0 ∧ v.1 • A+v.2.1 • B+v.2.2 • C=0 := by
  let T := triangleFrame A B C
  let L := positiveCoordinates.comp (M.toLinearMap.comp T)
  have noninj : ¬Function.Injective L := by
    intro inj
    have impossible := LinearMap.finrank_le_finrank_of_injective inj
    simpa [finrank_prod] using impossible
  have exists_kernel : ∃ v, L v=0 ∧ v≠0 := by
    by_contra! trivial
    exact noninj (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr trivial))
  obtain ⟨v,hit,nonzero⟩ := exists_kernel
  refine ⟨v,nonzero,M.injective ?_⟩
  rw [map_zero]
  apply zero_of_positive_coordinates _ hit
  change splitForm (M (v.1 • A+v.2.1 • B+v.2.2 • C))=0
  rw [map_add,map_add,map_smul,map_smul,map_smul]
  exact split_on_three _ _ _ a b c ab ac bc

private theorem sum_zero_of_midpoint (M : Transformation) (a b : Space 3)
    (mid : splitForm (M ((1/2:ℝ) • a+(1/2:ℝ) • b,1))=0) : splitForm (M (a,1)+M (b,1))=0 := by
  have eq : ((a,1) : Homogeneous)+(b,1)=2 • ((1/2:ℝ) • a+(1/2:ℝ) • b,1) := by
    apply Prod.ext
    · change a+b=(2:ℕ) • ((1/2:ℝ) • a+(1/2:ℝ) • b)
      rw [two_nsmul]; module
    · norm_num
  rw [← map_add,eq,map_nsmul]
  generalize M ((1/2:ℝ) • a+(1/2:ℝ) • b,1)=p at *
  rw [two_nsmul]
  simp only [splitForm,Prod.fst_add,Prod.snd_add,PiLp.add_apply] at *
  linear_combination 4*mid

/-- If the three sides of an affine triangle belong to the nonsingular
projective quadric, the third vertex lies on the line through the first
two. Only the vertices and three midpoints are needed. -/
theorem split_triangle_collinear (M : Transformation) {a b c : Space 3} (ne : a≠b)
    (A : splitForm (M (a,1))=0) (B : splitForm (M (b,1))=0) (C : splitForm (M (c,1))=0)
    (ab : splitForm (M ((1/2:ℝ) • a+(1/2:ℝ) • b,1))=0)
    (ac : splitForm (M ((1/2:ℝ) • a+(1/2:ℝ) • c,1))=0)
    (bc : splitForm (M ((1/2:ℝ) • b+(1/2:ℝ) • c,1))=0) :
    ∃ t : ℝ, c=a+t • (b-a) := by
  obtain ⟨⟨u,v,w⟩,nz,lin⟩ := triangle_relation M (a,1) (b,1) (c,1) A B C
    (sum_zero_of_midpoint M a b ab) (sum_zero_of_midpoint M a c ac) (sum_zero_of_midpoint M b c bc)
  have sum : u+v+w=0 := by simpa using congrArg Prod.snd lin
  have point : u • a+v • b+w • c=0 := congrArg Prod.fst lin
  have nonzero : w≠0 := by
    intro e
    have U : u= -v := by linarith
    have cancel : v • (b-a)=0 := by rw [U,e,zero_smul,add_zero,neg_smul] at point; rw [smul_sub]; abel_nf at point ⊢; exact point
    have V := (smul_eq_zero.mp cancel).resolve_right (sub_ne_zero.mpr ne.symm)
    apply nz
    simp [U,V,e]
  refine ⟨-v/w,?_⟩
  ext i
  have value := congrArg (fun x : Space 3 => x i) point
  simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.zero_apply,smul_eq_mul] at value
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp [nonzero]
  linear_combination value-a i*sum

private theorem line_meets_stem_once {a e v p : Space 3} {s t : ℝ}
    (transverse : e ∉ ℝ ∙ v) (own : p=a+s • e) (stem : p=a+t • v) : p=a := by
  by_cases z : s=0
  · simpa [z] using own
  · have eq := add_left_cancel (own.symm.trans stem)
    apply False.elim (transverse _)
    apply Submodule.mem_span_singleton.mpr
    refine ⟨s⁻¹*t,?_⟩
    rw [← smul_smul,← eq,smul_smul,inv_mul_cancel₀ z,one_smul]

/-- Distinct members of one family crossing the same stem line of the
projective quadric are disjoint in the whole affine space. -/
theorem distinct_transverse_lines_disjoint (M : Transformation) {a b e f : Space 3} (different : a≠b)
    (eTransverse : e ∉ ℝ ∙ (b-a)) (fTransverse : f ∉ ℝ ∙ (b-a))
    (stem : ∀ s : ℝ, splitForm (M (a+s • (b-a),1))=0)
    (first : ∀ s : ℝ, splitForm (M (a+s • e,1))=0)
    (second : ∀ s : ℝ, splitForm (M (b+s • f,1))=0) :
    Disjoint {x | ∃ s : ℝ, x=a+s • e} {x | ∃ s : ℝ, x=b+s • f} := by
  apply Set.disjoint_left.mpr
  rintro p ⟨u,hu⟩ ⟨v,hv⟩
  have mid (x d : Space 3) (s : ℝ) :
      (1/2:ℝ) • x+(1/2:ℝ) • (x+s • d)=x+(s/2) • d := by module
  have AB : (1/2:ℝ) • a+(1/2:ℝ) • b=a+(1/2:ℝ) • (b-a) := by module
  obtain ⟨t,st⟩ := split_triangle_collinear M (c:=p) different (by simpa using first 0) (by simpa using second 0)
    (by rw [hu]; exact first u) (by rw [AB]; exact stem (1/2))
    (by rw [hu,mid]; exact first _) (by rw [hv,mid]; exact second _)
  have pa := line_meets_stem_once eTransverse hu st
  have pb := line_meets_stem_once fTransverse hv (t:=t-1) (by rw [st]; module)
  exact different (pa.symm.trans pb)

end AFEquality.RuledQuadric
