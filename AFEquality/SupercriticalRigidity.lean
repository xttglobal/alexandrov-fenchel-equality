/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.EquatorialAssembly
import AFEquality.CenteredProjection
import AFEquality.OneSlotExtension
import AFEquality.PlanarAreaRigidity
import AFEquality.SupportedSimpleRigidity

/-! Equality in Alexandrov–Fenchel for arbitrary supercritical polytopal
reference tuples, in every dimension and for arbitrary convex test bodies. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory FacetMatrix FacetMatrix.SimpleFacetChart
open scoped RealInnerProductSpace

theorem supercritical_polytopal_null_translate (m : ℕ) (C : Fin m → Body (m+2))
    (pc : ∀ j, IsPolytope (C j)) (sc : SupercriticalCollection C) (P Q : Body (m+2))
    (null : (mixedAreaMeasure (Fin.cons P C)).toMeasure = (mixedAreaMeasure (Fin.cons Q C)).toMeasure) :
    ∃ s : Space (m+2), ∀ z ∈ (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support,
      sphereSupport P z - sphereSupport Q z = ⟪z.val,s⟫ := by
  induction m with
  | zero =>
    obtain ⟨s,e⟩ := (planar_area_eq_iff_translate P Q C).mp null
    refine ⟨s,fun z _ => ?_⟩
    change h P z.val - h Q z.val = _
    rw [e,h_add,h_point]
    ring
  | succ m ih =>
    let H := C 0
    let D := Fin.tail C
    have c : Fin.cons H D = C := Fin.cons_self_tail C
    have sc' : SupercriticalCollection (Fin.cons H D) := c ▸ sc
    have pD (j) : IsPolytope (D j) := pc j.succ
    have tests := (area_eq_iff_pairings P Q C).mp null
    obtain ⟨X,Y,_,_,pair,trace,dom⟩ := polytopal_one_slot_extension H D (pc 0) pD sc'.critical P Q (c ▸ tests)
    let f := sphereSupport X - sphereSupport Y
    let S := (affineSpan ℝ (H : Set (Space (m+3)))).direction
    have localRep : ∀ᵐ v : Metric.sphere (0:S) 1 ∂(volume : Measure S).toSphere,
        ∃ s : Space (m+3), ∀ z ∈ (quadraticArea D (segmentBody 0 (ambientUnit S v).val) (ballBody _)).support,
          f z = ⟪z.val,s⟫ := by
      filter_upwards [sc'.ae_project_tail] with v lowerSC
      let u := ambientUnit S v
      let L := tangentCoordinates u
      let π := linearImage L
      have pπ (j) : IsPolytope (π (D j)) := by
        obtain ⟨V,finite,eq⟩ := pD j
        refine ⟨L '' V,finite.image _,?_⟩
        change L '' (D j : Set (Space (m+3))) = _
        rw [eq,L.image_convexHull]
      obtain ⟨s,on⟩ := ih (fun j => π (D j)) pπ lowerSC (π X) (π Y)
        (projected_area_null H X Y D sc' pair dom u v.val.property)
      exact ⟨liftTangent u s,lift_translation_on_slice u D X Y s on⟩
    obtain ⟨s,on⟩ := assemble_equatorial_translations H D (pc 0) pD sc' f localRep
    refine ⟨s,fun z hz => ?_⟩
    have hz' : z ∈ (mixedAreaMeasure (Fin.cons (ballBody _) (Fin.cons H D))).toMeasure.support := c ▸ hz
    have eq := trace hz'
    rw [← show f z = sphereSupport P z - sphereSupport Q z from eq]
    apply on
    rw [quadraticArea_comm]
    exact hz'

theorem supercritical_polytopal_area_iff_supported_translate {m : ℕ} (C : Fin m → Body (m+2))
    (pc : ∀ j, IsPolytope (C j)) (sc : SupercriticalCollection C) (P Q : Body (m+2)) :
    (mixedAreaMeasure (Fin.cons P C)).toMeasure = (mixedAreaMeasure (Fin.cons Q C)).toMeasure ↔
      ∃ z, EqOn (sphereSupport P) (sphereSupport (Q+pointBody z))
        (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support := by
  refine ⟨fun e => ?_,fun ⟨s,on⟩ => area_eq_of_supported_translate C P Q s on⟩
  obtain ⟨s,on⟩ := supercritical_polytopal_null_translate m C pc sc P Q e
  refine ⟨s,fun z hz => ?_⟩
  have sub := on z hz
  change h P z.val-h Q z.val = _ at sub
  change h P z.val = h (Q+pointBody s) z.val
  rw [h_add,h_point]
  linarith only [sub]

theorem supercritical_polytopal_equality_iff_supported_homothety {m : ℕ} (C : Fin m → Body (m+2))
    (pc : ∀ j, IsPolytope (C j)) (sc : SupercriticalCollection C)
    (P Q : Body (m+2)) (pos : 0 < afVolume P Q C) :
    AFEqualityCase P Q C ↔ ∃ a : ℝ, 0 < a ∧ ∃ z, EqOn (sphereSupport P)
      (sphereSupport (a • Q+pointBody z)) (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support := by
  refine ⟨fun eq => ?_,fun ⟨a,ha,z,on⟩ => equality_of_supported_homothety C P Q ha z on⟩
  obtain ⟨a,ha,e⟩ := area_eq_after_dilation C P Q pos eq
  exact ⟨a,ha,(supercritical_polytopal_area_iff_supported_translate C pc sc P (a • Q)).mp e⟩

end AFEquality
