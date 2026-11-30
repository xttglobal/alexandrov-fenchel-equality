/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CompositeBodies
import AFEquality.IntrinsicAnnihilator

/-! Support differences modulo linear functions, represented by all intrinsic area tests. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {n m : ℕ}

theorem supportMap_add (K L : Body n) : sphereSupport (K+L) = sphereSupport K+sphereSupport L :=
  ContinuousMap.ext fun u => h_add K L u.val

theorem supportMap_smul {c : ℝ} (hc : 0 ≤ c) (K : Body n) : sphereSupport (c • K) = c • sphereSupport K :=
  ContinuousMap.ext fun u => h_smul hc K u.val

/-- The space of differences of support functions, with its real vector-space structure. -/
def differenceSpace (n : ℕ) : Submodule ℝ C(Sphere n,ℝ) where
  carrier := supportDifferences n
  zero_mem' := ⟨0,0,(sub_self _).symm⟩
  add_mem' := by
    rintro _ _ ⟨K,L,rfl⟩ ⟨P,Q,rfl⟩
    exact ⟨K+P,L+Q,by rw [supportMap_add,supportMap_add]; abel⟩
  smul_mem' := by
    rintro c _ ⟨K,L,rfl⟩
    rcases le_or_gt 0 c with pos | neg
    · exact ⟨c • K,c • L,by rw [supportMap_smul pos,supportMap_smul pos,smul_sub]⟩
    · exact ⟨(-c) • L,(-c) • K,by rw [supportMap_smul (neg_nonneg.mpr neg.le),supportMap_smul (neg_nonneg.mpr neg.le),
        smul_sub,neg_smul,neg_smul]; abel⟩

def asDifference (K L : Body n) : differenceSpace n := ⟨sphereSupport K - sphereSupport L,⟨K,L,rfl⟩⟩

def sphereIntegralMap (μ : Measure (Sphere n)) [IsFiniteMeasure μ] : C(Sphere n,ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ u, f u ∂μ
  map_add' f g := integral_add
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' c f := integral_const_mul c f

def shapeTests (d : ℕ) : differenceSpace (d+1) →ₗ[ℝ] ((Fin d → Body (d+1)) → ℝ) :=
  LinearMap.pi fun A => (sphereIntegralMap (mixedAreaMeasure A)).comp (differenceSpace (d+1)).subtype

theorem shapeTests_difference (K L : Body (m+1)) (A : Fin m → Body (m+1)) :
    shapeTests m (asDifference K L) A = ((m+1:ℕ):ℝ) *
      (mixedVolume (Fin.cons K A) - mixedVolume (Fin.cons L A)) := by
  change (sphereIntegralMap (mixedAreaMeasure A)) (sphereSupport K-sphereSupport L) = _
  rw [map_sub]
  change (∫ u, sphereSupport K u ∂(mixedAreaMeasure A)) - (∫ u, sphereSupport L u ∂(mixedAreaMeasure A)) = _
  rw [(mixedAreaMeasure_represents A).2,(mixedAreaMeasure_represents A).2,mul_sub]

/-- For every critical-block dimension, the kernel of all area tests is precisely the linear
functions on its sphere. Thus the quotient by this kernel is exactly 𝒟 modulo translations. -/
theorem kernel_shapeTests (f : differenceSpace (m+2)) :
    f ∈ LinearMap.ker (shapeTests (m+1)) ↔ ∃ v : Space (m+2), ∀ u : Sphere (m+2), f.val u = ⟪u.val,v⟫ := by
  obtain ⟨K,L,rep⟩ := f.property
  have eqf : f = asDifference K L := Subtype.ext rep
  constructor
  · intro zero
    have eq (A : Fin (m+1) → Body (m+2)) : mixedVolume (Fin.cons K A) = mixedVolume (Fin.cons L A) := by
      have test := congrFun (LinearMap.mem_ker.mp zero) A
      rw [eqf,shapeTests_difference] at test
      exact sub_eq_zero.mp ((mul_eq_zero.mp test).resolve_left (by positivity))
    obtain ⟨z,hz⟩ := translate_of_all_pairings (defect_comparisons m) K L eq
    refine ⟨z,fun u => ?_⟩
    rw [eqf,hz]
    change h (L+pointBody z) u.val - h L u.val = _
    rw [h_add,h_point,add_sub_cancel_left]
  · rintro ⟨v,hv⟩
    apply LinearMap.mem_ker.mpr
    funext A
    change (∫ u, f.val u ∂(mixedAreaMeasure A)) = 0
    simp_rw [hv]
    have eq := (mixedAreaMeasure_represents A).2 (pointBody v)
    rw [mixedVolume_point (Ks:=Fin.cons (pointBody v) A) 0 v (Fin.cons_zero ..),mul_zero] at eq
    simpa only [sphereSupport,ContinuousMap.coe_mk,h_point] using eq

end AFEquality.SubspaceProduct
