/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledEnvelope
import AFEquality.RuledQuadricFlatTransport

/-! Values, full minimal faces and all subtuple extremality tests under replacement. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter
open scoped Classical Topology

/-- The old and new functions agree on the entire ruling line through a
piece point, including points of the line outside the replacement ball. -/
theorem ballEnvelope_eq_along_ruling {Ω P : Set (Space 3)} (ho : IsOpen Ω) {f : Space 3 → ℝ}
    (hf : ConvexOn ℝ Ω f) {c : Space 3} {r : ℝ} (hr : 0 < r) (inc : closedBall c r ⊆ Ω)
    (piece : ∀ x ∈ P, height x = 0) (adapt : ∀ x ∈ ball c r, height x = 0 → x ∈ P)
    (i : Fin 3) (flat : ∀ x ∈ P, ∀ d, graphRulingDirection i x d → d ∈ flatDirectionsOn Ω f x)
    {x : Space 3} (hx : x ∈ P) {d : Space 3} (hd : graphRulingDirection i x d) (t : ℝ) :
    ballEnvelope c r f (x+t • d) = f (x+t • d) := by
  by_cases h : x+t • d ∈ ball c r
  · exact ballEnvelope_eq_on_piece ho hf hr inc piece adapt i flat
      (adapt _ h (ruling_direction_stays_on_graph (piece x hx) hd t))
  · exact (ballEnvelope_properties ho hf hr inc).2.2.1 h

/-- All supporting planes at a point have the same slope on its flat directions. -/
private theorem slopes_agree_on_flat {Ω : Set (Space 3)} {f : Space 3 → ℝ}
    (hf : ConvexOn ℝ Ω f) {x d : Space 3} (hx : x ∈ Ω) (hd : d ∈ flatDirectionsOn Ω f x)
    {p q : Space 3 →L[ℝ] ℝ} (hp : p ∈ subgradOn Ω f x) (hq : q ∈ subgradOn Ω f x) : p d = q d := by
  rw [flatDirectionsOn_eq_lineGerms hf hx hp] at hd
  obtain ⟨t,ht,a,b⟩ := (mem_lineGerms_iff ..).mp hd
  have e := contact_intercept a (show x ∈ contactSet Ω f p from ⟨hx,hp⟩)
  have e' := contact_intercept b (show x ∈ contactSet Ω f p from ⟨hx,hp⟩)
  have l := hq _ a.1
  have u := hq _ b.1
  simp only [map_add,map_sub,map_smul,smul_eq_mul] at e e' l u
  exact (mul_left_cancel₀ ht.ne') (show t*p d=t*q d by linarith)

/-- For any old supporting plane and any new supporting plane, the
minimal faces of the contact sets through the marked point coincide. -/
private theorem flatFace_eq_of_agree_along_flats {Ω : Set (Space 3)} {f g : Space 3 → ℝ}
    (hf : ConvexOn ℝ Ω f) (hg : ConvexOn ℝ Ω g) {x : Space 3} (hx : x ∈ Ω)
    (major : ∀ y, f y ≤ g y) (atx : g x = f x)
    (directions : flatDirectionsOn Ω g x = flatDirectionsOn Ω f x)
    (along : ∀ d ∈ flatDirectionsOn Ω f x, g (x+d) = f (x+d))
    {p q : Space 3 →L[ℝ] ℝ} (hp : p ∈ subgradOn Ω f x) (hq : q ∈ subgradOn Ω g x) :
    flatFace (contactSet Ω g q) (convex_contactSet hg q) x ⟨hx,hq⟩ =
      flatFace (contactSet Ω f p) (convex_contactSet hf p) x ⟨hx,hp⟩ := by
  have pg : p ∈ subgradOn Ω g x := fun y hy => by rw [atx]; exact (hp y hy).trans (major y)
  have test {F : Space 3 → ℝ} {s : Space 3 →L[ℝ] ℝ} (atX : s ∈ subgradOn Ω F x) {y : Space 3} :
      y ∈ contactSet Ω F s ↔ y ∈ Ω ∧ F y = F x + s (y-x) := by
    constructor
    · intro h
      have e := contact_intercept h (show x ∈ contactSet Ω F s from ⟨hx,atX⟩)
      exact ⟨h.1,by rw [map_sub]; linarith⟩
    · rintro ⟨hy,eq⟩
      refine ⟨hy,fun z hz => ?_⟩
      have h := atX z hz
      rw [eq,map_sub,map_sub]
      rw [map_sub] at h
      linarith
  ext y
  change (y ∈ contactSet Ω g q ∧ y-x ∈ lineGerms _ _ _ _) ↔
    (y ∈ contactSet Ω f p ∧ y-x ∈ lineGerms _ _ _ _)
  have dirG := Set.ext_iff.mp (flatDirectionsOn_eq_lineGerms hg hx hq) (y-x)
  have dirF := Set.ext_iff.mp (flatDirectionsOn_eq_lineGerms hf hx hp) (y-x)
  simp only [SetLike.mem_coe] at dirG dirF
  rw [← dirG,← dirF,directions,test hq,test hp]
  by_cases h : y-x ∈ flatDirectionsOn Ω f x
  · have eq := along _ h
    rw [add_sub_cancel] at eq
    rw [eq,atx,slopes_agree_on_flat hg hx (directions.symm ▸ h) hq pg]
  · simp [h]

/-- The geometry before replacement on the selected quadric piece. -/
structure RuledPiece (Ω P : Set (Space 3)) (F : Fin 3 → Space 3 → ℝ) : Prop where
  inside : P ⊆ Ω
  graph : ∀ x ∈ P, height x = 0
  extreme : ∀ x ∈ P, RuledQuadric.extremeOn Ω F x
  ruling : ∀ i x, x ∈ P → ∀ d, d ∈ flatDirectionsOn Ω (F i) x ↔ graphRulingDirection i x d

/-- Replacing the entries by boundary envelopes keeps the ruled piece. The
indices in the minimal-face assertion may be any subcollection. Both
covectors are arbitrary on their respective entries. -/
theorem RuledPiece.replace {Ω P : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ}
    (old : RuledPiece Ω P F) (ho : IsOpen Ω) (hf : ∀ i, ConvexOn ℝ Ω (F i))
    {c : Space 3} {r : ℝ} (hr : 0 < r) (inc : closedBall c r ⊆ Ω)
    (adapt : ∀ x ∈ ball c r, height x = 0 → x ∈ P) :
    let G i := ballEnvelope c r (F i)
    RuledPiece Ω P G ∧ (∀ i, EqOn (G i) (F i) P) ∧
    ∀ x ∈ P, ∀ I : Finset (Fin 3),
      flatDirectionsOn Ω (∑ i ∈ I, G i) x = flatDirectionsOn Ω (∑ i ∈ I, F i) x ∧
      ∀ p ∈ subgradOn Ω (∑ i ∈ I,F i) x, ∀ q ∈ subgradOn Ω (∑ i ∈ I,G i) x,
        {y ∈ contactSet Ω (∑ i ∈ I,G i) q | y-x ∈ flatDirectionsOn Ω (∑ i ∈ I,G i) x} =
        {y ∈ contactSet Ω (∑ i ∈ I,F i) p | y-x ∈ flatDirectionsOn Ω (∑ i ∈ I,F i) x} := by
  intro G
  have props i := ballEnvelope_properties ho (hf i) hr inc
  have hg i : ConvexOn ℝ Ω (G i) := (props i).1
  have eq i := ballEnvelope_eq_on_piece ho (hf i) hr inc old.graph adapt i
    (fun x hx d => (old.ruling i x hx d).mpr)
  have along i {x : Space 3} (hx : x ∈ P) {d : Space 3} (mem : d ∈ flatDirectionsOn Ω (F i) x) (t : ℝ) :=
    ballEnvelope_eq_along_ruling ho (hf i) hr inc old.graph adapt i
      (fun z hz v => (old.ruling i z hz v).mpr) hx ((old.ruling i x hx d).mp mem) t
  have dirs (i) {x : Space 3} (hx : x ∈ P) : flatDirectionsOn Ω (G i) x = flatDirectionsOn Ω (F i) x := by
    refine (flatDirectionsOn_subset_of_touch (hf i) (fun z _ => (props i).2.1 z) (eq i hx).symm).antisymm ?_
    intro d hd
    obtain ⟨t,ht,ha,hb,e⟩ := hd
    refine ⟨t,ht,ha,hb,?_⟩
    have h := along i hx (show d ∈ flatDirectionsOn Ω (F i) x from ⟨t,ht,ha,hb,e⟩)
    change ballEnvelope c r (F i) _ + ballEnvelope c r (F i) _ = _
    rw [h t,show x-t • d = x+(-t) • d by module,h (-t),neg_smul,← sub_eq_add_neg,eq i hx]
    exact e
  have ds {x : Space 3} (hx : x ∈ P) (I : Finset (Fin 3)) :
      flatDirectionsOn Ω (∑ i ∈ I,G i) x = flatDirectionsOn Ω (∑ i ∈ I,F i) x := by
    ext d
    rw [flatDirectionsOn_sum ho (hf 0).1 (old.inside hx) G hg,flatDirectionsOn_sum ho (hf 0).1 (old.inside hx) F hf]
    simp only [dirs _ hx]
  refine ⟨⟨old.inside,old.graph,fun x hx I hi => ?_,fun i x hx d => ?_⟩,eq,?_⟩
  · rw [ds hx I]
    exact old.extreme x hx I hi
  · rw [dirs i hx]
    exact old.ruling i x hx d
  intro x hx I
  refine ⟨ds hx I,?_⟩
  intro p hp q hq
  have cv (H : Fin 3 → Space 3 → ℝ) (ch : ∀ i, ConvexOn ℝ Ω (H i)) :
      ConvexOn ℝ Ω (∑ i ∈ I,H i) := by
    clear hp hq
    induction I using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact convexOn_const (0:ℝ) (hf 0).1
    | insert j I hj ih => rw [Finset.sum_insert hj]; exact (ch j).add ih
  have face := flatFace_eq_of_agree_along_flats (cv F hf) (cv G hg) (old.inside hx)
    (fun y => by simp only [Finset.sum_apply]; exact Finset.sum_le_sum fun i _ => (props i).2.1 y)
    (by simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ => eq i hx)
    (ds hx I) (fun d hd => by
      rw [flatDirectionsOn_sum ho (hf 0).1 (old.inside hx) F hf] at hd
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun i hi => by simpa using along i hx (hd i hi) 1) hp hq
  unfold flatFace at face
  simpa only [flatDirectionsOn_eq_lineGerms (cv G hg) (old.inside hx) hq,
    flatDirectionsOn_eq_lineGerms (cv F hf) (old.inside hx) hp,SetLike.mem_coe] using face

end AFEquality.Parabolic
