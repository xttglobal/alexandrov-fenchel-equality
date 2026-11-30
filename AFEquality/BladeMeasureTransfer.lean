/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BladeAtomicMoments
import AFEquality.BladeBlockTests
import AFEquality.BlockDomination

/-! Isolating one intrinsic atom in the positive measure lifted to an
ambient critical block. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped NNReal RealInnerProductSpace
variable {n q : ℕ}

private theorem outside_atom_support (μ : Measure (Sphere n)) (finite : μ.support.Finite) (z : Sphere n) :
    (μ.restrict {z}ᶜ).support ⊆ μ.support \ {z} := by
  apply Measure.support_subset_of_isClosed finite.diff.isClosed
  filter_upwards [ae_restrict_of_ae Measure.support_mem_ae,ae_restrict_mem (μ:=μ) (measurableSet_singleton z).compl] with u hu hz
  exact ⟨hu,hz⟩

private theorem integrate_moment (μ : Measure (Sphere n)) [IsFiniteMeasure μ] (x : Space n) :
    Integrable (fun u : Sphere n => ⟪u.val,x⟫) μ :=
  (continuous_subtype_val.inner continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Any two centered finite measures of finite support and equal mass at
z differ by two full-dimensional diagonal area measures whose supports
avoid z. -/
theorem realize_away_from_atom (μ ν : Measure (Sphere (n+2))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (cm : centeredSpherical μ) (cn : centeredSpherical ν) (fm : μ.support.Finite) (fn : ν.support.Finite)
    (z : Sphere (n+2)) (equal : μ {z} = ν {z}) :
    ∃ (P Q : Body (n+2)),
      let A := (mixedAreaMeasure (fun _ : Fin (n+1) => P)).toMeasure
      let B := (mixedAreaMeasure (fun _ : Fin (n+1) => Q)).toMeasure
      A.support.Finite ∧ B.support.Finite ∧ z ∉ A.support ∧ z ∉ B.support ∧ μ+B=ν+A := by
  obtain ⟨η,hη,fη,aη,cη,sη⟩ := spanning_measure_avoiding z
  letI := hη
  let mass := (μ {z}).toReal
  let corr := avoidingMoment z (mass • z.val)
  letI := corr.finite
  let U := μ.restrict {z}ᶜ + corr.measure + η
  let V := ν.restrict {z}ᶜ + corr.measure + η
  have build (ρ : Measure (Sphere (n+2))) [IsFiniteMeasure ρ] (cen : centeredSpherical ρ)
      (finite : ρ.support.Finite) (eq : ρ {z}=μ {z}) :
      let Z := ρ.restrict {z}ᶜ+corr.measure+η
      centeredSpherical Z ∧ spanningSpherical Z ∧ Z.support.Finite ∧ z ∉ Z.support := by
    dsimp only
    refine ⟨fun x => ?_,?_,?_,?_⟩
    · let g := fun u : Sphere (n+2) => ⟪u.val,x⟫
      have split := congrArg (fun ξ : Measure (Sphere (n+2)) => ∫ u, g u ∂ξ)
        (Measure.restrict_add_restrict_compl (μ:=ρ) (measurableSet_singleton z))
      rw [integral_add_measure (integrate_moment _ _) (integrate_moment _ _),Measure.restrict_singleton,
        integral_smul_measure,integral_dirac,eq,cen x] at split
      rw [integral_add_measure (integrate_moment _ _) (integrate_moment _ _),
        integral_add_measure (integrate_moment _ _) (integrate_moment _ _),corr.moment,cη x,add_zero,
        real_inner_smul_left,add_comm]
      exact split
    · apply top_unique
      rw [← sη]
      exact Submodule.span_mono (image_mono (Measure.support_mono (Measure.le_add_left le_rfl)))
    · rw [Measure.support_add,Measure.support_add]
      exact ((finite.diff.subset (outside_atom_support ρ finite z)).union corr.support_finite).union fη
    · rw [Measure.support_add,Measure.support_add]
      exact fun h => h.elim (fun h => h.elim (fun h => (outside_atom_support ρ finite z h).2 rfl) corr.avoid) aη
  obtain ⟨uc,us,uf,ua⟩ := build μ cm fm rfl
  obtain ⟨vc,vs,vf,va⟩ := build ν cn fn equal.symm
  obtain ⟨P,_,pe⟩ := minkowski_existence U uc us
  obtain ⟨Q,_,qe⟩ := minkowski_existence V vc vs
  refine ⟨P,Q,?_⟩
  dsimp only
  rw [pe,qe]
  refine ⟨uf,vf,ua,va,?_⟩
  have atom : μ.restrict {z} = ν.restrict {z} := by rw [Measure.restrict_singleton,Measure.restrict_singleton,equal]
  have hm := Measure.restrict_add_restrict_compl (μ:=μ) (measurableSet_singleton z)
  have hn := Measure.restrict_add_restrict_compl (μ:=ν) (measurableSet_singleton z)
  dsimp only [U,V]
  conv_lhs => lhs; rw [← hm,atom]
  conv_rhs => lhs; rw [← hn]
  abel

set_option maxHeartbeats 1200000 in
/-- A block replacement with matched mass at z preserves the ambient
measure on every measurable subset of the corresponding positive blade. -/
theorem matched_atom_on_blade (S : Submodule ℝ (Space (q+(n+1)+1))) (s : Module.finrank ℝ S = n+2)
    (c : Module.finrank ℝ Sᗮ = q) (R : Fin q → Body (q+(n+1)+1)) (A B : Fin (n+1) → Body (n+2))
    (fa : (mixedAreaMeasure A).toMeasure.support.Finite) (fb : (mixedAreaMeasure B).toMeasure.support.Finite)
    (z : Sphere (n+2)) (a b : ℝ≥0)
    (mass : (a • (mixedAreaMeasure A : Measure _)) {z} = (b • (mixedAreaMeasure B : Measure _)) {z})
    (U : Set (Sphere (q+(n+1)+1))) (ms : MeasurableSet U) (sub : U ⊆ positiveBlade S s z) :
    (a • (blockArea S s R A : Measure _)) U = (b • (blockArea S s R B : Measure _)) U := by
  let α := (mixedAreaMeasure A).toMeasure
  let β := (mixedAreaMeasure B).toMeasure
  have center (Z : Fin (n+1) → Body (n+2)) (t : ℝ≥0) : centeredSpherical (t • (mixedAreaMeasure Z).toMeasure) := by
    intro x
    rw [integral_smul_nnreal_measure,mixedArea_centered Z x,smul_zero]
  have fin (Z : Fin (n+1) → Body (n+2)) (t : ℝ≥0) (f : (mixedAreaMeasure Z).toMeasure.support.Finite) :
      (t • (mixedAreaMeasure Z).toMeasure).support.Finite := by
    apply f.subset
    exact Measure.support_subset_of_isClosed Measure.isClosed_support
      (Measure.ae_smul_measure (Measure.support_mem_ae (μ := (mixedAreaMeasure Z).toMeasure)) t)
  obtain ⟨P,Q,fP,fQ,pz,qz,rel⟩ := realize_away_from_atom (a • α) (b • β) (center A a) (center B b)
    (fin A a fa) (fin B b fb) z mass
  let D : Fin 4 → Fin (n+1) → Body (n+2) := ![A,B,fun _ => P,fun _ => Q]
  let l : Fin 4 → ℝ≥0 := ![a,0,0,1]
  let r : Fin 4 → ℝ≥0 := ![0,b,1,0]
  have ambient := ambient_block_measure_relation S s c D l r R
  have eq : a • (blockArea S s R A).toMeasure + (blockArea S s R (fun _ => Q)).toMeasure =
      b • (blockArea S s R B).toMeasure + (blockArea S s R (fun _ => P)).toMeasure := by
    simpa [blockArea,D,l,r,Fin.sum_univ_succ] using ambient (by simpa [D,l,r,α,β,Fin.sum_univ_succ] using rel)
  have no (K : Body (n+2)) (f : (mixedAreaMeasure (fun _ : Fin (n+1) => K)).toMeasure.support.Finite)
      (out : z ∉ (mixedAreaMeasure (fun _ : Fin (n+1) => K)).toMeasure.support) :
      (blockArea S s R (fun _ => K)).toMeasure U = 0 := by
    have dis := no_blade_outside_support S s c R (fun _ => K) f z out
    exact measure_mono_null (fun x hx => Set.disjoint_left.mp dis (sub hx)) Measure.measure_compl_support
  have test := congrArg (fun μ : Measure _ => μ U) eq
  simpa only [Measure.add_apply,no P fP pz,no Q fQ qz,add_zero] using test

end AFEquality.SubspaceProduct
