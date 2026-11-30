/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolarPairAnnihilationAlgebra

/-! Bilinearity and symmetry of the mixed cofactor in the two testing covectors. -/

noncomputable section
namespace AFEquality.Extrusion.PolarPair
open Matrix

def cofactorPairMap (H G : Mat 3) : Vec 3 →ₗ[ℝ] Vec 3 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (cofactorPair H G)
    (by intros; simp [cofactorPair,form,map_add,add_dotProduct,mul_add,Finset.sum_add_distrib])
    (by intros; simp [cofactorPair,form,map_smul,smul_dotProduct,smul_eq_mul,
      Finset.mul_sum,mul_left_comm])
    (by intros; simp [cofactorPair,form,map_add,mulVec_add,dotProduct_add,mul_add,Finset.sum_add_distrib])
    (by intros; simp [cofactorPair,form,map_smul,mulVec_smul,dotProduct_smul,smul_eq_mul,
      Finset.mul_sum,mul_left_comm])

theorem cofactorPair_symm {H G : Mat 3} (hH : Hᵀ = H) (hG : Gᵀ = G) (u v : Vec 3) :
    cofactorPair H G u v = cofactorPair H G v u := by
  unfold cofactorPair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have swap : G k j = G j k := congrFun (congrFun hG j) k
  rw [swap]
  congr 1
  simpa only [form,hH] using dotProduct_transpose_mulVec H _ _

theorem cofactorPair_basis_expansion (H G : Mat 3) (u v : Vec 3) :
    (∑ a, ∑ b, u a * v b * cofactorPair H G (Pi.single a 1) (Pi.single b 1)) =
      cofactorPair H G u v := by
  have expand (x : Vec 3) : (∑ j, x j • Pi.single j (1:ℝ)) = x := by
    ext j; simp [Finset.sum_apply,Pi.single_apply]
  let L := cofactorPairMap H G
  change _ = L u v
  conv_rhs => rw [← expand u,← expand v]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change _ = v a * (u b * cofactorPair H G _ _)
  ring

end AFEquality.Extrusion.PolarPair
