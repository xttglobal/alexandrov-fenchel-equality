/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.EnvelopeContacts
import AFEquality.SummedFlats
import Mathlib.Analysis.Convex.Jensen

/-! The equality locus of a boundary envelope and its relation to the
flat directions of the original function. -/

noncomputable section
namespace AFEquality.Parabolic
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem envelope_eq_iff_mem_contact_hull {S Ω : Set E} (hs : IsCompact S) (hin : convexHull ℝ S ⊆ Ω)
    {φ : E → ℝ} (hc : ConvexOn ℝ Ω φ) (cont : ContinuousOn φ S) {x : E}
    (hx : x ∈ convexHull ℝ S) {p : E →L[ℝ] ℝ} (hp : p ∈ subgradOn Ω φ x) :
    φ x = boundaryEnvelope S φ x ↔ x ∈ convexHull ℝ (S ∩ contactSet Ω φ p) := by
  have xc : x ∈ contactSet Ω φ p := ⟨hin hx,hp⟩
  have conv := hc.subset hin (convex_convexHull ℝ S)
  refine ⟨mem_contact_hull_of_envelope_eq hs hin cont hx xc,?_⟩
  intro mem
  obtain ⟨ι,hι,v,w,boundary,_,pos,sum,bar⟩ := eq_pos_convex_span_of_mem_convexHull mem
  have vS (j) : v j ∈ S ∩ contactSet Ω φ p := boundary (mem_range_self j)
  have atV (j) : boundaryEnvelope S φ (v j) = p (v j)+(φ x-p x) := by
    rw [boundaryEnvelope_eq_on_boundary hs cont conv (vS j).1]
    linarith [contact_intercept (vS j).2 xc]
  have upper := (convex_boundaryEnvelope hs cont).map_sum_le (t := Finset.univ)
    (fun j _ => (pos j).le) sum (fun j _ => subset_convexHull ℝ S (vS j).1)
  rw [bar] at upper
  simp only [atV,smul_eq_mul,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,sum,one_mul] at upper
  have ep := congrArg p bar
  simp only [map_sum,map_smul,smul_eq_mul] at ep
  exact (le_boundaryEnvelope hs cont conv (fun _ _ => le_rfl) hx).antisymm (by linarith)

theorem flatDirectionsOn_subset_of_touch {Ω : Set E} {φ ψ : E → ℝ} (hf : ConvexOn ℝ Ω φ)
    (major : ∀ z ∈ Ω, φ z ≤ ψ z) {x : E} (equal : φ x = ψ x) :
    flatDirectionsOn Ω ψ x ⊆ flatDirectionsOn Ω φ x := by
  rintro d ⟨t,ht,ha,hb,flat⟩
  have mid := hf.2 ha hb (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  rw [show (1/2:ℝ) • (x+t • d)+(1/2:ℝ) • (x-t • d) = x by module] at mid
  simp only [smul_eq_mul] at mid
  exact ⟨t,ht,ha,hb,by linarith [major _ ha,major _ hb]⟩

end AFEquality.Parabolic
