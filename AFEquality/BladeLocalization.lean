/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BladeMeasureTransfer
import AFEquality.BladeDisk
import AFEquality.WeakContinuity

/-! Transfer from a slice to a continuously varying disk calibration. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory Filter
open scoped RealInnerProductSpace NNReal Topology
variable {q n : ℕ}

theorem measurableSet_positiveBlade (S : Submodule ℝ (Space (q+n+1))) (s : Module.finrank ℝ S = n+1)
    (z : Sphere (n+1)) : MeasurableSet (positiveBlade S s z) := by
  let p := fun w : Sphere (q+n+1) => orthogonalCoordinates S s w.val
  have cp : Continuous p := (orthogonalCoordinates S s).continuous_of_finiteDimensional.comp continuous_subtype_val
  have cz : Continuous (fun w => ⟪z.val,p w⟫) := continuous_const.inner cp
  have unit : ⟪z.val,z.val⟫ = 1 := by rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp z.property,one_pow]
  have eq : positiveBlade S s z = {w | 0 < ⟪z.val,p w⟫} ∩ {w | p w = ⟪z.val,p w⟫ • z.val} := by
    ext w
    constructor
    · rintro ⟨a,ha,hw⟩
      change 0 < ⟪z.val,p w⟫ ∧ p w = ⟪z.val,p w⟫ • z.val
      change p w = a • z.val at hw
      rw [hw,real_inner_smul_right,unit,mul_one]
      exact ⟨ha,rfl⟩
    · exact fun h => ⟨_,h.1,h.2⟩
  rw [eq]
  exact (isOpen_lt continuous_const cz).measurableSet.inter (isClosed_eq cp (cz.smul continuous_const)).measurableSet

theorem atom_positive_of_finite_support {α : Type*} [TopologicalSpace α] [T2Space α]
    [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α]
    (μ : Measure α) {z : α} (finite : μ.support.Finite) (mem : z ∈ μ.support) : 0 < μ {z} := by
  let F := μ.support \ {z}
  have cls : IsClosed F := finite.diff.isClosed
  have nz : 0 < μ Fᶜ := (Measure.mem_support_iff_forall _).mp mem _ (cls.isOpen_compl.mem_nhds
    (show z ∉ F from fun h => h.2 rfl))
  have eq : μ Fᶜ = μ {z} := by
    apply measure_congr
    filter_upwards [Measure.support_mem_ae (μ:=μ)] with x hx
    change (x ∉ μ.support \ {z}) = (x = z)
    simp [hx]
  exact eq ▸ nz

def bladeCoordinate (S : Submodule ℝ (Space (q+n+1))) (s : Module.finrank ℝ S = n+1)
    (z : Sphere (n+1)) (w : Sphere (q+n+1)) : ℝ := max 0 ⟪z.val,orthogonalCoordinates S s w.val⟫

theorem bladeCoordinate_of_ray (S : Submodule ℝ (Space (q+n+1))) (s : Module.finrank ℝ S = n+1)
    (z : Sphere (n+1)) (w : Sphere (q+n+1)) (a : ℝ) (ha : 0 < a) (eq : orthogonalCoordinates S s w.val = a • z.val) :
    bladeCoordinate S s z w = a := by
  simp [bladeCoordinate,eq,real_inner_smul_right,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp z.property,ha.le]

theorem positive_disk_coordinate_on_blade (S : Submodule ℝ (Space (q+n+1))) (s : Module.finrank ℝ S = n+1)
    (c : Module.finrank ℝ Sᗮ = q) (R : Fin q → Body (q+n+1)) (z : Sphere (n+1))
    (w : Sphere (q+n+1)) (mem : w ∈ (blockArea S s R (fun _ => bladeDisk z)).toMeasure.support)
    (pos : 0 < bladeCoordinate S s z w) : w ∈ positiveBlade S s z := by
  let p := orthogonalCoordinates S s w.val
  have ne : p ≠ 0 := by
    intro e
    change 0 < max 0 ⟪z.val,p⟫ at pos
    simp [e] at pos
  let y := unitDirection p ne
  have repr : ‖p‖ • y.val = p := NormedSpace.norm_smul_normalize p
  have on : w ∈ positiveBlade S s y := ⟨‖p‖,norm_pos_iff.mpr ne,repr.symm⟩
  let κ := (mixedAreaMeasure (fun _ : Fin n => bladeDisk z)).toMeasure
  have fin : κ.support.Finite := ((finite_singleton (oppositeRay z)).insert z).subset (disk_support_poles z)
  have support : y ∈ κ.support := by
    by_contra off
    exact Set.disjoint_left.mp (no_blade_outside_support S s c R (fun _ => bladeDisk z) fin y off) on mem
  rcases disk_support_poles z support with eq|eq
  · exact eq ▸ on
  · have same : y = oppositeRay z := eq
    change 0 < max 0 ⟪z.val,p⟫ at pos
    rw [← repr,same] at pos
    change 0 < max 0 ⟪z.val,‖p‖ • (-z.val)⟫ at pos
    rw [real_inner_smul_right,inner_neg_right,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp z.property] at pos
    simp [norm_nonneg p] at pos

theorem matched_restriction (S : Submodule ℝ (Space (q+(n+1)+1))) (s : Module.finrank ℝ S = n+2)
    (c : Module.finrank ℝ Sᗮ = q) (R : Fin q → Body (q+(n+1)+1)) (A B : Fin (n+1) → Body (n+2))
    (fa : (mixedAreaMeasure A).toMeasure.support.Finite) (fb : (mixedAreaMeasure B).toMeasure.support.Finite)
    (z : Sphere (n+2)) (a b : ℝ≥0)
    (mass : (a • (mixedAreaMeasure A).toMeasure) {z} = (b • (mixedAreaMeasure B).toMeasure) {z}) :
    (a • (blockArea S s R A).toMeasure).restrict (positiveBlade S s z) =
      (b • (blockArea S s R B).toMeasure).restrict (positiveBlade S s z) := by
  ext U ms
  rw [Measure.restrict_apply ms,Measure.restrict_apply ms]
  exact matched_atom_on_blade S s c R A B fa fb z a b mass _ (ms.inter (measurableSet_positiveBlade S s z))
    inter_subset_right

end AFEquality.SubspaceProduct
