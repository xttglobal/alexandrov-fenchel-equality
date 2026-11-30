/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SimpleChartInequality
import AFEquality.PlanarInequality

noncomputable section
namespace AFEquality
open Set Filter
open scoped Topology Pointwise
open FacetMatrix

/-- The ordinary Alexandrov–Fenchel inequality for arbitrary compact convex
bodies, in every ambient dimension at least two. -/
theorem alexandrov_fenchel (m : ℕ) (K L : Body (m+2)) (C : Fin m → Body (m+2)) :
    afVolume K K C * afVolume L L C ≤ afVolume K L C ^ 2 := by
  induction m with
  | zero => exact Planar.alexandrov_fenchel K L C
  | succ m ih =>
    apply af_of_common_fan_polytopes _ K L C
    intro R polyR centerR P Q E common
    obtain ⟨ι,ft,de,ne,A,ref⟩ := exists_simple_facet_chart R polyR centerR
    letI := ft
    letI := de
    letI := ne
    let all : Fin (m+3) → Body (m+3) := Fin.cons P (Fin.cons Q E)
    have data (i) : IsPolytope (all i) ∧ faceRefines A.body (all i) := by
      obtain ⟨poly,_,hr,_⟩ := common (all i) ⟨i,rfl⟩
      exact ⟨poly,ref.trans hr⟩
    have pol (i) : IsPolytope (E i) := (data i.succ.succ).1
    have rf (i) : faceRefines A.body (E i) := (data i.succ.succ).2
    obtain ⟨x,hx⟩ := (E 0).nonempty
    let B := E 0 + pointBody (-x)
    have origin : (0 : Space (m+3)) ∈ B := ⟨x,hx,-x,rfl,add_neg_cancel _⟩
    have pB := (pol 0).add (isPolytope_pointBody (-x))
    let H := fun t : ℝ => B + t • A.body
    let D := fun (t : ℝ) (i : Fin m) => E i.succ + t • A.body
    let F : ℝ → Fin (m+1) → Body (m+3) := fun t => Fin.cons (H t) (D t)
    let C' : Fin (m+1) → Body (m+3) := Fin.cons B (Fin.tail E)
    have lim (B : Body (m+3)) : Tendsto (fun t : ℝ => B+t • A.body) (𝓝[>] 0) (𝓝 B) := by
      have H : Tendsto (fun t : ℝ => B+t • A.body) (𝓝 0) (𝓝 (B+0)) :=
        ((continuous_body_add _).tendsto (B,0)).comp
          (tendsto_const_nhds.prodMk_nhds (tendsto_smul_body_zero A.body))
      simpa using H.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have limit (Y Z : Body (m+3)) : Tendsto (fun t : ℝ => afVolume Y Z (F t))
        (𝓝[>] 0) (𝓝 (afVolume Y Z C')) := by
      apply (continuous_mixedVolume (m+3)).continuousAt.tendsto.comp
      apply tendsto_pi_nhds.2
      intro i
      exact Fin.cases tendsto_const_nhds (fun j => Fin.cases tendsto_const_nhds
        (fun k => Fin.cases (lim B) (fun l => lim (E l.succ)) k) j) i
    have remove_translation (Y Z : Body (m+3)) : afVolume Y Z C' = afVolume Y Z E := by
      change afVolume Y Z (Fin.cons (E 0 + pointBody (-x)) (Fin.tail E)) = _
      rw [swap_first_third,afVolume_translate,swap_first_third,Fin.cons_self_tail]
    have approx : afVolume P P C' * afVolume Q Q C' ≤ afVolume P Q C'^2 := by
      apply le_of_tendsto_of_tendsto ((limit P P).mul (limit Q Q)) ((limit P Q).pow 2)
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht
      have cen : (0 : Space (m+3)) ∈ interior (H t : Set _) := by
        simpa [H] using mem_interior_body_add B (t • A.body) origin (smul_body_centered _ A.centered ht)
      exact af_on_simple_chart A (H t) B (D t) ht rfl pB ((rf 0).add (faceRefines_pointBody A.body (-x))) cen
        (fun j => (pol j.succ).add (A.poly.smul t)) (fun j => (rf j.succ).add ((faceRefines.refl A.body).smul ht.le))
        (fun j => ⟨t,E j.succ,ht,rfl⟩) (fun Y Z F _ _ _ => ih Y Z F)
        P Q (data 0).1 (data (0 : Fin (m+2)).succ).1 (data 0).2 (data (0 : Fin (m+2)).succ).2
    simpa only [remove_translation] using approx

end AFEquality
