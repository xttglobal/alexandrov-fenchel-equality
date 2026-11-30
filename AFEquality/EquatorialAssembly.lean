/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.EquatorialSupports
import AFEquality.SegmentTraceContinuity

noncomputable section
namespace AFEquality
open Set MeasureTheory FacetMatrix.SimpleFacetChart
open scoped RealInnerProductSpace
variable {m n : ℕ}

/-- In the reference body's direction sphere every proper lower-rank
ambient subspace has spherical Haar measure zero. -/
private theorem ambient_avoids (S T : Submodule ℝ (Space n)) (small : Module.finrank ℝ T < Module.finrank ℝ S) :
    ∀ᵐ v : Metric.sphere (0:S) 1 ∂(volume : Measure S).toSphere, (ambientUnit S v).val ∉ T := by
  let J := T.comap S.subtype
  apply sphere_avoids_submodule (volume : Measure S) J
  intro eq
  have incl : S ≤ T := fun x hx => show (⟨x,hx⟩ : S) ∈ J by rw [eq]; trivial
  exact (not_le_of_gt small) (Submodule.finrank_mono incl)

/-- Glue the translations on the generic equatorial sections of a
supercritical polytopal family into one ambient translation. -/
theorem assemble_equatorial_translations (H : Body (m+3)) (D : Fin m → Body (m+3))
    (hp : IsPolytope H) (dp : ∀ j, IsPolytope (D j)) (sc : SupercriticalCollection (Fin.cons H D))
    (f : C(Sphere (m+3),ℝ))
    (locals : let S := (affineSpan ℝ (H : Set (Space (m+3)))).direction
      ∀ᵐ v : Metric.sphere (0:S) 1 ∂(volume : Measure S).toSphere,
        ∃ s : Space (m+3), ∀ z ∈ (quadraticArea D (segmentBody 0 (ambientUnit S v).val) (ballBody _)).support,
          f z = ⟪z.val,s⟫) :
    ∃ s : Space (m+3), ∀ z ∈ (quadraticArea D H (ballBody _)).support, f z = ⟪z.val,s⟫ := by
  classical
  let S := (affineSpan ℝ (H : Set (Space (m+3)))).direction
  let K := Metric.sphere (0:S) 1
  let σ := (volume : Measure S).toSphere
  let u (v : K) := ambientUnit S v
  let valid (v : K) (s : Space (m+3)) := ∀ z ∈ (quadraticArea D (segmentBody 0 (u v).val) (ballBody _)).support,
    f z = ⟪z.val,s⟫
  let s (v : K) : Space (m+3) := if h : ∃ w, valid v w then h.choose else 0
  let good (v : K) := valid v (s v) ∧ SupercriticalCollection (fun j => linearImage (tangentCoordinates (u v)) (D j))
  have many : ∀ᵐ v ∂σ, good v := by
    filter_upwards [locals,sc.ae_project_tail] with v hV hsc
    refine ⟨?_,hsc⟩
    have e : ∃ w, valid v w := hV
    simpa only [s,dif_pos e] using e.choose_spec
  have rank : 3 ≤ Module.finrank ℝ S := by
    have := sc {0} (Finset.singleton_nonempty _)
    rw [Finset.card_singleton,collectionRank_singleton] at this
    exact this
  letI : Nontrivial S := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank ℝ S by omega)
  letI : Nonempty K := (NormedSpace.sphere_nonempty (E := S).mpr (show (0:ℝ) ≤ 1 by norm_num)).to_subtype
  obtain ⟨w,hw⟩ := many.exists
  have line (i : K) : Module.finrank ℝ (ℝ ∙ (u i).val) = 1 :=
    finrank_span_singleton (fun e => by simpa [e] using mem_sphere_zero_iff_norm.mp (u i).property)
  obtain ⟨v,hv,ind⟩ := (many.and (ambient_avoids S (ℝ ∙ (u w).val) (by rw [line]; omega))).exists
  let V := ℝ ∙ (u v).val
  let W := ℝ ∙ (u w).val
  have small : Module.finrank ℝ (V ⊔ W : Submodule ℝ (Space (m+3))) < Module.finrank ℝ S := by
    have bound := Submodule.finrank_sup_add_finrank_inf_eq V W
    have a : Module.finrank ℝ V = 1 := line v
    have b : Module.finrank ℝ W = 1 := line w
    omega
  have comp (i j : K) (hi : good i) (hj : good j) (ne : (u i).val ∉ ℝ ∙ (u j).val) :
      s i-s j ∈ (ℝ ∙ (u i).val) ⊔ (ℝ ∙ (u j).val) := by
    have e := equatorial_translations_compatible D f (u j) (u i) hj.2 ne (s j) (s i) hj.1 hi.1
    rw [sup_comm]
    simpa only [neg_sub] using (Submodule.neg_mem _ e)
  obtain ⟨p,glue⟩ := glue_normal_lines (u v).val (u w).val (s v) (s w) ind (comp v w hv hw ind)
  let F := f - sphereSupport (pointBody p)
  have lift : ∀ᵐ i : K ∂σ, ∀ z ∈ (quadraticArea D (segmentBody 0 (u i).val) (ballBody _)).support, F z = 0 := by
    filter_upwards [many,ambient_avoids S (V ⊔ W) small] with i hi out
    have iv : (u i).val ∉ V := fun mem => out ((le_sup_left : V ≤ V ⊔ W) mem)
    have iw : (u i).val ∉ W := fun mem => out ((le_sup_right : W ≤ V ⊔ W) mem)
    obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp
      (glue (u i).val (s i) out (comp i v hi hv iv) (comp i w hi hw iw))
    intro z hz
    change f z - h (pointBody p) z.val = 0
    rw [h_point,hi.1 z hz,← inner_sub_right,← e,real_inner_smul_right,orthogonal_on_segment_support _ D z hz,mul_zero]
  refine ⟨p,fun z hz => ?_⟩
  have eq := segment_trace_from_ae H D hp dp F lift z hz
  change f z - h (pointBody p) z.val = 0 at eq
  simpa only [h_point] using sub_eq_zero.mp eq

end AFEquality
