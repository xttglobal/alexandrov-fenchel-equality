/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NullExtremeInteriorPhysicalData
import AFEquality.NullExtremeInteriorBending
import AFEquality.NullExtremeInteriorCoincidence
import AFEquality.NullExtremeInteriorPencilPlane

/-! An original all-extreme patch cannot carry even one chord satisfying
the transverse pencil identity for its bending measure. -/

noncomputable section
namespace AFEquality.NullExtremeInterior.CommonPatch
open Set Metric MeasureTheory Extrusion Parabolic RuledQuadric
open scoped Topology

private theorem normalized_mem_span {u v : Space 2} (h : atHeight u 1 ∈ ℝ ∙ atHeight v 1) : u=v := by
  obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp h
  have height := congrArg (fun x : Space 3 => x 2) eq
  have hc : c=1 := by simpa using height
  rw [hc,one_smul] at eq
  simpa using congrArg horizontal eq.symm

variable {Ω F a R} {S : GapNullBall Ω F a R} {σ : Equiv.Perm (Fin 3)} (C : CommonPatch S σ)

theorem distinct_lines {j : Fin 3} (Q : ChordPatch Ω (F j)) {x} (hx : x∈C.P.O) (hq : x∈Q.O)
    (ne : C.P.slope x ≠ Q.slope x) : gapFlatSpace Ω (F (σ 0)) x ≠ gapFlatSpace Ω (F j) x := by
  intro eq
  have mem : atHeight (C.P.slope x) 1∈gapFlatSpace Ω (F (σ 0)) x := by
    rw [C.P.line _ hx]; exact Submodule.mem_span_singleton_self _
  rw [eq,Q.line _ hq] at mem
  exact ne (normalized_mem_span mem)

theorem excludes_leaf {y : Space 2} (base : atHeight y 0∈C.P.O) {b : ℝ} (bp : 0<b)
    (fit : ∀ s∈Ioo (-b) b, chartPoint C.P.w y s∈C.P.O) (k : Measure ℝ)
    (bend : IsBendOn (fun s => F (σ 2) (chartPoint C.P.w y s)) (Ioo (-b) b) k)
    (E₀ E₁ : Matrix2) (psd : ∀ s∈Ioo (-b) b, (pencil E₀ E₁ s).PosSemidef)
    (rep : ∀ᵐ s ∂k.restrict (Ioo (-b) b), ∃ r>0, ∀ i j, pencil E₀ E₁ s i j =
      r * C.partnerVector (chartPoint C.P.w y s) i * C.partnerVector (chartPoint C.P.w y s) j) : False := by
  let X := chartPoint C.P.w y
  let d := atHeight (C.P.w y) 1
  let z := atHeight y 0
  let u := fun s => atHeight (C.Q.slope (X s)) 1
  let I := Ioo (-b) b
  have along (s) (hs : s∈I) : C.P.slope (X s)=C.P.w y :=
    C.P.along _ base _ (fit _ hs) (C.P.forward_line base s)
  have e (s) (hs : s∈I) : project (C.P.w y) (u s)=C.partnerVector (X s) := by
    rw [C.vector_agrees (fit _ hs),along _ hs]
    simp [u,X]
  have ct : Continuous X := by
    have l := funext (chartPoint_eq_line C.P.w y)
    rw [show X=fun s => z+s • d from l]; fun_prop
  have cv : ContinuousOn (fun s => project (C.P.w y) (u s)) I := by
    have q := C.Q.continuousSlope.comp ct.continuousOn (fun s hs => C.inQ (fit s hs))
    exact (q.sub (continuousOn_const (c := C.P.w y))).congr (fun s _ => by simp [u])
  let W := ballWindow S
  let g := ballEntry S (σ 2)
  let g' := chartFunction 0 (W.representative 0 g)
  have cc := continuousOn_univ.mp ((convexOn_chartFunction 0 (W.representative 0 g)).continuousOn isOpen_univ)
  have xl (s : ℝ) : X s=z+s • d := chartPoint_eq_line ..
  have charges (l r : ℝ) (lr : l<r) (incl : Ioo l r⊆I) : 0<k (Ioo l r) := by
    apply chord_bending_pos_of_extension (g:=F (σ 2)) z d (I:=I) (u:=fun s => g' (X s))
    · intro s hs; rw [←xl]; exact C.P.inside (fit _ hs)
    · exact cc.comp ct
    · intro s hs; rw [←xl]; exact W.representative_eq 0 g (ball_subset_closedBall (C.inBall (fit _ hs)))
    · simpa only [←xl] using bend
    · intro s hs h
      rw [←xl] at h
      have mem : d ∈ gapFlatSpace Ω (F (σ 2)) (X s) := Submodule.subset_span h
      rw [C.G.line _ (C.inG (fit _ hs))] at mem
      exact C.neG _ (fit _ hs) ((along _ hs).trans (normalized_mem_span mem))
    · exact lr
    · exact incl
  have rp : ∀ᵐ s ∂k.restrict I, ∃ r>0, ∀ i j, pencil E₀ E₁ s i j =
      r * project (C.P.w y) (u s) i * project (C.P.w y) (u s) j := by
    filter_upwards [rep,ae_restrict_mem isOpen_Ioo.measurableSet] with s h hs
    rw [e _ hs]; exact h
  obtain ⟨H,rk,ax,partner⟩ := leaf_directions_on_one_plane _ _ _ bp k charges psd u cv
    (fun s hs => by rw [e _ hs]; exact C.vector_nonzero (fit _ hs)) rp
  have force := coincidence_of_partner_plane S σ C.P C.Q base (C.inBall base) (C.extreme _ base)
    (C.distinct_lines _ base (C.inQ base) (C.neQ _ base)) bp (fun s hs => C.inQ (fit _ hs)) H rk ax partner
  exact C.distinct_lines _ base (C.inG base) (C.neG _ base) force

end AFEquality.NullExtremeInterior.CommonPatch
