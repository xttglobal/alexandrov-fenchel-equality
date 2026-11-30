/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BlockProjectionSpace
import AFEquality.BlockDomination

/-! The canonical normalized composite projection to an intrinsic difference modulo linear functions. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {q d : ℕ}

abbrev ShapeQuotient (d : ℕ) := differenceSpace (d+1) ⧸ LinearMap.ker (shapeTests d)

variable (S : Submodule ℝ (Space (q+d+1))) (s : Module.finrank ℝ S = d+1)
    (c : Module.finrank ℝ Sᗮ = q) (B : Fin q → Body (q+d+1))

def blockTrace (γ : ℝ) : differenceSpace (q+d+1) →ₗ[ℝ] ((Fin d → Body (d+1)) → ℝ) :=
  (((q+d).factorial : ℝ) / ((d.factorial : ℝ)*γ)) •
    LinearMap.pi (fun A => (sphereIntegralMap (mixedAreaMeasure (Fin.append B (includeBody S s ∘ A)))).comp
      (differenceSpace (q+d+1)).subtype)

theorem blockTrace_apply (γ : ℝ) (f : differenceSpace (q+d+1)) (A : Fin d → Body (d+1)) :
    blockTrace S s B γ f A = ((q+d).factorial : ℝ) / ((d.factorial : ℝ)*γ) *
      (∫ u, f.val u ∂(mixedAreaMeasure (Fin.append B (includeBody S s ∘ A)))) := rfl

theorem blockTrace_difference (γ : ℝ) (P Q : Body (q+d+1)) (A : Fin d → Body (d+1)) :
    blockTrace S s B γ (asDifference P Q) A =
      ((q+d).factorial : ℝ) / ((d.factorial : ℝ)*γ) * ((q+d+1:ℕ):ℝ) *
      (mixedVolume (Fin.cons P (Fin.append B (includeBody S s ∘ A))) -
       mixedVolume (Fin.cons Q (Fin.append B (includeBody S s ∘ A)))) := by
  rw [blockTrace_apply, mul_assoc]
  congr 1
  exact shapeTests_difference P Q _

include c

theorem blockTrace_mem_range {γ : ℝ} (hg : 0 < γ) (f : differenceSpace (q+d+1)) :
    blockTrace S s B γ f ∈ LinearMap.range (shapeTests d) := by
  obtain ⟨P,Q,rep⟩ := f.property
  have eqf : f = asDifference P Q := Subtype.ext rep
  obtain ⟨U,hu,_⟩ := composite_body S s c B P
  obtain ⟨W,hw,_⟩ := composite_body S s c B Q
  refine ⟨γ⁻¹ • asDifference U W,?_⟩
  funext A
  rw [eqf,map_smul,Pi.smul_apply,smul_eq_mul,shapeTests_difference,blockTrace_difference]
  have a := hu A
  have b := hw A
  simp only [Nat.factorial_succ, Nat.cast_mul] at a b
  field_simp [hg.ne',Nat.factorial_ne_zero]
  linear_combination b - a

/-- The block projection `Π_I` of §3 of the paper, taking its values directly in the
quotient of intrinsic support differences by linear functions. For block dimension at
least two, the kernel used for this quotient is identified explicitly by
`kernel_shapeTests`. -/
def blockProjection {γ : ℝ} (hg : 0 < γ) : differenceSpace (q+d+1) →ₗ[ℝ] ShapeQuotient d :=
  (shapeTests d).quotKerEquivRange.symm.toLinearMap.comp
    ((blockTrace S s B γ).codRestrict (shapeTests d).range (blockTrace_mem_range S s c B hg))

/-- Equality in the quotient is precisely the intrinsic mixed-volume identity for every test tuple. -/
theorem blockProjection_eq_iff {γ : ℝ} (hg : 0 < γ) (f : differenceSpace (q+d+1)) (p : differenceSpace (d+1)) :
    blockProjection S s c B hg f = (LinearMap.ker (shapeTests d)).mkQ p ↔
      ∀ A, blockTrace S s B γ f A = shapeTests d p A := by
  let e := (shapeTests d).quotKerEquivRange
  let z : (shapeTests d).range := ⟨blockTrace S s B γ f,blockTrace_mem_range S s c B hg f⟩
  change e.symm z = Submodule.Quotient.mk p ↔ _
  constructor
  · intro h A
    have eq := congrArg (fun w => ((e w : (shapeTests d).range) : (Fin d → Body (d+1)) → ℝ)) h
    rw [LinearEquiv.apply_symm_apply] at eq
    exact congrFun eq A
  · intro h
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact Subtype.ext (funext h)

/-- Linear ambient functions are zero under the normalized projection. -/
theorem blockProjection_kills_linear {γ : ℝ} (hg : 0 < γ) (f : differenceSpace (q+d+1))
    (x : Space (q+d+1)) (lin : ∀ u : Sphere (q+d+1), f.val u = ⟪u.val,x⟫) :
    blockProjection S s c B hg f = 0 := by
  rw [← (LinearMap.ker (shapeTests d)).mkQ.map_zero]
  apply (blockProjection_eq_iff S s c B hg f 0).mpr
  intro A
  rw [map_zero,blockTrace_apply]
  simp_rw [lin]
  rw [mixedArea_centered _ x,mul_zero] <;> rfl

/-- A zero ambient pairing implies that each representative of the projected class is
centered for the selected intrinsic area. -/
theorem blockProjection_balance {γ : ℝ} (hg : 0 < γ) (f : differenceSpace (q+d+1)) (p : differenceSpace (d+1))
    (rep : blockProjection S s c B hg f = (LinearMap.ker (shapeTests d)).mkQ p)
    (A : Fin d → Body (d+1)) (zero : (∫ u, f.val u ∂(mixedAreaMeasure (Fin.append B (includeBody S s ∘ A)))) = 0) :
    (∫ u, p.val u ∂(mixedAreaMeasure A)) = 0 := by
  have e := (blockProjection_eq_iff S s c B hg f p).mp rep A
  rw [blockTrace_apply,zero,mul_zero] at e
  exact e.symm

/-- The defining identity of the block projection, with both differences
represented by their compact convex bodies. The equality includes the
ambient and intrinsic factorial factors. -/
theorem normalized_block_pairing {γ : ℝ} (hg : 0 < γ) (P Q : Body (q+d+1)) (U W : Body (d+1))
    (rep : blockProjection S s c B hg (asDifference P Q) =
      (LinearMap.ker (shapeTests d)).mkQ (asDifference U W)) (A : Fin d → Body (d+1)) :
    ((q+d+1).factorial : ℝ) * (mixedVolume (Fin.cons P (Fin.append B (includeBody S s ∘ A))) -
      mixedVolume (Fin.cons Q (Fin.append B (includeBody S s ∘ A)))) =
      ((d+1).factorial : ℝ) * γ * (mixedVolume (Fin.cons U A)-mixedVolume (Fin.cons W A)) := by
  have e := (blockProjection_eq_iff S s c B hg _ _).mp rep A
  rw [blockTrace_difference,shapeTests_difference,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_eq_iff (mul_ne_zero (by positivity) hg.ne')] at e
  simp only [Nat.factorial_succ,Nat.cast_mul]
  linear_combination e

theorem blockProjection_balance_of_equal_pairings {γ : ℝ} (hg : 0 < γ) (P Q : Body (q+d+1))
    (p : differenceSpace (d+1)) (rep : blockProjection S s c B hg (asDifference P Q) =
      (LinearMap.ker (shapeTests d)).mkQ p) (A : Fin d → Body (d+1))
    (eq : mixedVolume (Fin.cons P (Fin.append B (includeBody S s ∘ A))) =
      mixedVolume (Fin.cons Q (Fin.append B (includeBody S s ∘ A)))) :
    (∫ u, p.val u ∂(mixedAreaMeasure A)) = 0 := by
  apply blockProjection_balance S s c B hg _ p rep A
  change shapeTests (q+d) (asDifference P Q) (Fin.append B (includeBody S s ∘ A)) = 0
  rw [shapeTests_difference,eq,sub_self,mul_zero]

end AFEquality.SubspaceProduct
