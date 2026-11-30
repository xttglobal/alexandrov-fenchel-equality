/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.OneSlotAreaExtension
import AFEquality.PolytopalFacetChart

noncomputable section
namespace AFEquality
open Set FacetMatrix FacetMatrix.SimpleFacetChart
variable {m : ℕ}

/-- Every mixed-area null difference for a critical polytopal tuple admits a
polytopal representative with nonpositive signed square area after removing
any distinguished reference (written first). -/
theorem polytopal_one_slot_extension (H : Body (m+3)) (D : Fin m → Body (m+3))
    (pH : IsPolytope H) (pD : ∀ j, IsPolytope (D j)) (crit : CriticalCollection (Fin.cons H D))
    (P Q : Body (m+3)) (null : ∀ T, afVolume T P (Fin.cons H D) = afVolume T Q (Fin.cons H D)) :
    ∃ X Y : Body (m+3), IsPolytope X ∧ IsPolytope Y ∧
      (∀ T, afVolume T X (Fin.cons H D) = afVolume T Y (Fin.cons H D)) ∧
      EqOn (sphereSupport X - sphereSupport Y) (sphereSupport P - sphereSupport Q)
        (mixedAreaMeasure (Fin.cons (ballBody _) (Fin.cons H D))).toMeasure.support ∧
      quadraticArea D X X + quadraticArea D Y Y ≤ quadraticArea D X Y + quadraticArea D X Y := by
  let C : Fin (m+1) → Body (m+3) := Fin.cons H D
  obtain ⟨R,pol,center,_,ref⟩ := common_fan_approximation C (Fin.cases pH pD)
  obtain ⟨ι,ft,de,_,A,refA⟩ := exists_simple_facet_chart R pol center
  letI := ft
  letI := de
  have coarser (j) : faceRefines A.body (C j) :=
    (refA.trans (ref j 1 zero_lt_one).2.2.1).trans (faceRefines.left _ _)
  obtain ⟨X,Y,hX,hY,_,_,t,s,q⟩ := A.one_slot_area_extension H D pH pD
    (coarser 0) (fun j => coarser j.succ) crit P Q null
  exact ⟨X,Y,hX,hY,t,s,q⟩

end AFEquality
