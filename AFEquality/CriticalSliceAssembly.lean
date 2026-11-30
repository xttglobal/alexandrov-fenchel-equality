/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CriticalSliceTransfer
import AFEquality.CriticalBlockReconstruction
import AFEquality.TerminalCriticalBalance
import AFEquality.SegmentTraceContinuity

/-! Gluing the equatorial critical decompositions and recovering the
intrinsic balance on the original tuple. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory Filter FacetMatrix.SimpleFacetChart
open scoped RealInnerProductSpace
variable {k : ℕ}

set_option maxHeartbeats 1000000 in
theorem assemble_critical_slices (H : Body (k+3)) (D : Fin k → Body (k+3)) (pH : IsPolytope H) (pD : ∀ j, IsPolytope (D j))
    (hc : CriticalCollection (Fin.cons H D)) (G : BlockIndex (Fin.cons H D)) (head : 0 ∈ G.val)
    (X Y : Body (k+3)) (null : afVolume X (ballBody _) (Fin.cons H D)=afVolume Y (ballBody _) (Fin.cons H D))
    (locals : let S := (affineSpan ℝ (H : Set (Space (k+3)))).direction
      ∀ᵐ v : Metric.sphere (0:S) 1 ∂(volume : Measure S).toSphere, ∃ (s : Space (k+3)) (b : (I : BlockIndex (Fin.cons H D)) → BalancedBlock I),
        ∀ z ∈ (quadraticArea D (segmentBody 0 (ambientUnit S v).val) (ballBody _)).support,
          h X z.val-h Y z.val=⟪z.val,s⟫+∑ I, (b I).eval z.val) : SignedBlockDecomposition (Fin.cons H D) X Y := by
  classical
  let C : Fin (k+1) → Body (k+3) := Fin.cons H D
  let S := (affineSpan ℝ (H : Set (Space (k+3)))).direction
  let L := collectionSpan C G.val
  let d := G.property.2.1
  let p := orthogonalCoordinates L d
  let B := ballBody (k+3)
  have inside (i) (hi : i ∈ G.val) : (affineSpan ℝ (C i : Set (Space (k+3)))).direction ≤ L :=
    Finset.le_sup (f:=fun i => (affineSpan ℝ (C i : Set (Space (k+3)))).direction) hi
  have Hle : S ≤ L := inside 0 head
  have rank : 2 ≤ Module.finrank ℝ S := by
    have dim := hc {0} (Finset.singleton_nonempty _)
    rw [Finset.card_singleton,collectionRank_singleton] at dim
    exact dim
  letI : Nontrivial S := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ S)
  letI : Nonempty (Metric.sphere (0:S) 1) := (NormedSpace.sphere_nonempty (E:=S).mpr (show (0:ℝ) ≤ 1 by norm_num)).to_subtype
  obtain ⟨w,s,b,anchor⟩ := locals.exists
  let f0 := sphereSupport X - sphereSupport Y
  let off : C(Sphere (k+3),ℝ) := ⟨fun x => offBlockSum G b x.val,
    continuous_finsetSum _ fun I _ => (sphereSupport (I.embed (b I).P)).continuous.sub (sphereSupport (I.embed (b I).Q)).continuous⟩
  let f := f0-sphereSupport (pointBody s)-off
  have form (x : Sphere (k+3)) : f x=h X x.val-h Y x.val-⟪x.val,s⟫-offBlockSum G b x.val := by
    change h X x.val-h Y x.val-h (pointBody s) x.val-offBlockSum G b x.val=_
    rw [h_point]
  obtain ⟨ψ,glue⟩ := glue_selected_block C hc G f
  let F : C(Sphere (k+3),ℝ) := ⟨fun z => f z-radialValue ψ (p z.val),f.continuous.sub
    ((continuous_radialValue ψ).comp (p.continuous_of_finiteDimensional.comp continuous_subtype_val))⟩
  have trace : ∀ᵐ v : Metric.sphere (0:S) 1 ∂(volume : Measure S).toSphere, ∀ z ∈
      (quadraticArea D (segmentBody 0 (ambientUnit S v).val) B).support, F z=0 := by
    filter_upwards [locals] with v info
    obtain ⟨t,g,valid⟩ := info
    let u := ambientUnit S v
    let Z := segmentBody 0 u.val
    let U : Fin (k+1) → Body (k+3) := Fin.cons Z D
    have same (j) (out : j ∉ G.val) : U j=C j := by cases j using Fin.cases with
      | zero => exact (out head).elim
      | succ j => rfl
    have dir (j) (inG : j ∈ G.val) : (affineSpan ℝ (U j : Set (Space (k+3)))).direction ≤ L := by
      cases j using Fin.cases with
      | zero => exact segment_direction_inside (S:=L) (v:=u.val) (Hle v.val.property)
      | succ j => exact inside j.succ inG
    have poly (j) : IsPolytope (U j) := Fin.cases (isPolytope_segmentBody ..) pD j
    obtain ⟨M,N,eq⟩ := critical_slice_comparison H D hc G head f0 u (ambientUnit S w) v.val.property w.val.property t s g b valid anchor
    have swap : (mixedAreaMeasure (Fin.cons B U)).toMeasure=quadraticArea D Z B := quadraticArea_comm D B Z
    have full := (glue U same dir (fun j _ => poly j)).1 M N (fun z hz => (form z).trans (eq z (swap ▸ hz)))
    intro z hz
    exact sub_eq_zero.mpr (full z (swap.symm ▸ hz))
  have agree := segment_trace_from_ae H D pH pD F trace
  have poly (j) : IsPolytope (C j) := Fin.cases pH pD j
  obtain ⟨M,N,interp⟩ := (glue C (fun _ _ => rfl) inside (fun j _ => poly j)).2
  apply assemble_terminal_blocks C hc G X Y s b M N null
  intro z hz
  have eq := agree z ((quadraticArea_comm D B H) ▸ hz)
  exact (form z).symm.trans ((sub_eq_zero.mp eq).trans (interp z hz))

end AFEquality.SubspaceProduct
