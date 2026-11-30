/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NormalFormDimensionLowering
import Mathlib.Analysis.Convex.Topology

/-! A nontrivial fibre of the swept cube yields a whole straight segment
in its base rectangle. The flat direction is constant on this segment. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Metric Cubical Module
open scoped RealInnerProductSpace

def rectangleCoordinates (v : Fin 3 → ℝ) : Fin 2 → ℝ := fun i => v i.castSucc

theorem segment_of_swept_cube (b : (Fin 2 → ℝ) → Space 3)
    (d : (Fin 2 → ℝ) → Sphere 3) (axis : Space 3 → Submodule ℝ (Space 3))
    (cb : ContinuousOn b (cube (Fin 2))) (ib : InjOn b (cube (Fin 2)))
    (cd : ContinuousOn d (cube (Fin 2))) {r : ℝ} (rp : 0<r)
    (line : ∀ u∈cube (Fin 2), axis (b u)=ℝ ∙ (d u).val)
    (sweep : ∀ u∈cube (Fin 2), ∀ t∈Icc (-r) r,
      axis (b u+t • (d u).val)=axis (b u))
    (empty : interior {z | ∃ u∈cube (Fin 2), ∃ t∈Icc (-r) r, z=b u+t • (d u).val}=∅) :
    ∃ p q : Space 3, p≠q ∧ segment ℝ p q ⊆ b '' cube (Fin 2) ∧
      ∀ z∈segment ℝ p q, axis z=ℝ ∙ (q-p) := by
  let B (v : Fin 3 → ℝ) := b (rectangleCoordinates v)
  let D (v : Fin 3 → ℝ) := d (rectangleCoordinates v)
  let F (v : Fin 3 → ℝ) := B v+(r*v 2) • (D v).val
  have proj : MapsTo rectangleCoordinates (cube (Fin 3)) (cube (Fin 2)) :=
    fun _ hv => mem_cube.mpr (fun i => mem_cube.mp hv i.castSucc)
  have cp : Continuous rectangleCoordinates := continuous_pi (fun i => continuous_apply i.castSucc)
  have cB : ContinuousOn B (cube (Fin 3)) := cb.comp cp.continuousOn proj
  have cD : ContinuousOn D (cube (Fin 3)) := cd.comp cp.continuousOn proj
  have cF : ContinuousOn F (cube (Fin 3)) := cB.add
    ((continuous_const.mul (continuous_apply (2 : Fin 3))).continuousOn.smul
      (continuous_subtype_val.continuousOn.comp cD (mapsTo_univ ..)))
  have bound {v} (hv : v∈cube (Fin 3)) : r*v 2∈Icc (-r) r := by
    obtain ⟨l,h⟩ := mem_cube.mp hv 2
    constructor <;> nlinarith
  have em : interior (F '' cube (Fin 3))=∅ := by
    apply subset_empty_iff.mp
    rw [← empty]
    exact interior_mono (by rintro _ ⟨v,hv,rfl⟩; exact ⟨_,proj hv,_,bound hv,rfl⟩)
  obtain ⟨y,_,T,sub,connected,u,ut,v,vt,ne⟩ := nontrivial_fiber_of_empty_interior F cF em
  have atY {w} (hw : w∈T) : F w=y := (sub hw).2
  have inK {w} (hw : w∈T) := (sub hw).1
  have same {w} (hw : w∈T) : axis y=axis (B w) := by
    rw [← atY hw]; exact sweep _ (proj (inK hw)) _ (bound (inK hw))
  have dn (w) : (D w).val≠0 := by intro e; simpa [e] using mem_sphere_zero_iff_norm.mp (D w).property
  have diff : B u≠B v := by
    intro eq
    have bases := ib (proj (inK ut)) (proj (inK vt)) eq
    have dirs : D u=D v := congrArg d bases
    have fs := (atY ut).trans (atY vt).symm
    change B u+(r*u 2) • (D u).val=B v+(r*v 2) • (D v).val at fs
    rw [eq,dirs,add_right_inj] at fs
    have time := (smul_left_injective ℝ (dn v)) fs
    have last : u 2=v 2 := by nlinarith
    apply ne
    ext i
    fin_cases i
    · exact congrFun bases 0
    · exact congrFun bases 1
    · exact last
  let e := (D u).val
  have span : axis y=ℝ ∙ e := (same ut).trans (line _ (proj (inK ut)))
  let s (w : Fin 3 → ℝ) := ⟪B w-y,e⟫
  have repr {w} (hw : w∈T) : B w=y+s w • e := by
    have memD : (D w).val∈axis y := by rw [same hw,line _ (proj (inK hw))]; exact Submodule.mem_span_singleton_self _
    have eq : B w-y=(-(r*w 2)) • (D w).val := by rw [← atY hw]; simp [F]
    have mem : B w-y∈ℝ ∙ e := span ▸ (eq.symm ▸ (axis y).smul_mem _ memD)
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp mem
    have st : s w=t := by
      dsimp [s]; rw [← ht,real_inner_smul_left,real_inner_self_eq_norm_sq]
      simp only [e,mem_sphere_zero_iff_norm.mp (D u).property,one_pow,mul_one]
    rw [st,ht]; abel
  have cs : ContinuousOn s T := ((cB.mono (fun _ h => inK h)).sub continuousOn_const).inner continuousOn_const
  have cv : Convex ℝ (s '' T) := (connected.image _ cs).convex
  have onSegment {z} (hz : z∈segment ℝ (B u) (B v)) : ∃ w∈T, B w=z := by
    obtain ⟨a,b',ap,bp,one,eq⟩ := hz
    obtain ⟨w,hw,sw⟩ := cv (mem_image_of_mem s ut) (mem_image_of_mem s vt) ap bp one
    refine ⟨w,hw,?_⟩
    rw [← eq,repr ut,repr vt,repr hw,sw]
    simp only [smul_eq_mul,smul_add,smul_smul,add_smul]
    rw [show b'=1-a by linarith]
    module
  have chord : ℝ ∙ (B v-B u)=axis y := by
    have mem : B v-B u∈axis y := by
      rw [repr vt,repr ut,span]
      simpa only [add_sub_add_left_eq_sub] using
        (ℝ ∙ e).sub_mem ((ℝ ∙ e).smul_mem (s v) (Submodule.mem_span_singleton_self e))
          ((ℝ ∙ e).smul_mem (s u) (Submodule.mem_span_singleton_self e))
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr mem)
    rw [span,finrank_span_singleton (dn u),finrank_span_singleton (sub_ne_zero.mpr diff.symm)]
  refine ⟨B u,B v,diff,?_,?_⟩
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := onSegment hz
    exact ⟨_,proj (inK hw),rfl⟩
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := onSegment hz
    exact (same hw).symm.trans chord.symm

end AFEquality.RuledQuadric
