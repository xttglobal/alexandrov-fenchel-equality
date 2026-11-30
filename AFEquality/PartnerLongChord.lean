/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChordPartnerSimplex
import AFEquality.GapLengthRawChords

/-! Every partner on the base chord has a two-sided contact segment
of uniform length. A positive barycenter in dimension three uses at most
four vertices, hence one coefficient is at least a quarter. -/

noncomputable section
namespace AFEquality.Extrusion
open Set Metric Module Parabolic

theorem spherical_hull_long_chord {C : Set (Space 3)} (cv : Convex ℝ C) {x : Space 3} {r : ℝ} (hr : 0<r)
    (hull : x ∈ convexHull ℝ (sphere x r ∩ C)) :
    ∃ d : Space 3, ‖d‖=r/4 ∧ x+d ∈ C ∧ x-d ∈ C := by
  classical
  obtain ⟨ι,hi,z,w,vertex,ind,pos,total,bar⟩ := eq_pos_convex_span_of_mem_convexHull hull
  have points (j) := vertex (mem_range_self j)
  have pc (j) := (points j).2
  haveI : Nonempty ι := by
    by_contra! empty
    letI : IsEmpty ι := empty
    simp at total
  have rank := (vectorSpan ℝ (range z)).finrank_le
  rw [finrank_euclideanSpace_fin] at rank
  have size : Fintype.card ι ≤ 4 := ind.card_le_finrank_succ.trans (by omega)
  obtain ⟨i,big⟩ : ∃ i, 1/4 ≤ w i := by
    by_contra! small
    have strict := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty (fun i _ => small i)
    simp only [total,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at strict
    have bound : (Fintype.card ι : ℝ)≤4 := by exact_mod_cast size
    linarith
  let d := (1/4 : ℝ) • (z i-x)
  have norm : ‖d‖=r/4 := by rw [show ‖d‖=‖(1/4 : ℝ)‖*‖z i-x‖ from norm_smul ..,← dist_eq_norm,(points i).1]; norm_num; ring
  have xc : x ∈ C := bar ▸ cv.sum_mem (fun j _ => (pos j).le) total (fun j _ => pc j)
  have plus := cv xc (pc i) (by norm_num : 0 ≤ (3/4:ℝ)) (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num)
  let b (j : ι) := (5/4)*w j - if j=i then 1/4 else 0
  have bpos (j) : 0 ≤ b j := by
    by_cases e : j=i
    · subst j; simp [b]; linarith
    · simp [b,e,(pos j).le]
  have bsum : ∑ j, b j=1 := by simp [b,Finset.sum_sub_distrib,← Finset.mul_sum,total]; norm_num
  have neg := cv.sum_mem (fun j _ => bpos j) bsum (fun j _ => pc j)
  have equiv : ∑ j, b j • z j=(5/4 : ℝ) • x-(1/4 : ℝ) • z i := by
    simp only [b,sub_smul,Finset.sum_sub_distrib,mul_smul,ite_smul,zero_smul,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,← Finset.smul_sum,bar]
  rw [equiv] at neg
  exact ⟨d,norm,by convert plus using 1 <;> dsimp [d] <;> module,
    by convert neg using 1 <;> dsimp [d] <;> module⟩

theorem partner_symmetric_chord (i : Fin 4) (K : Body 4) (C : Fin 2 → Body 4)
    (x : Space 3) {s : ℝ} (hs : 0<s)
    (zero : (mixedAreaMeasure (Fin.cons K C)).toMeasure (gnomonic i '' ball x s)=0)
    (mem : gnomonic i x ∈ (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support) :
    let f := chartFunction i K
    ∃ d : Space 3, ‖d‖=s/4 ∧ f (x+d)+f (x-d)=2*f x := by
  intro f
  have cf := convexOn_chartFunction i K
  obtain ⟨p,hp⟩ := subgradOn_nonempty isOpen_univ cf (mem_univ x)
  have hull := mixed_contact_hull_on_chart_sphere i K C x x (mem_ball_self hs) zero mem hp
  have small : x ∈ convexHull ℝ (sphere x s ∩ contactSet univ f p) := by
    refine convexHull_mono ?_ hull
    exact fun _ h => ⟨h.1.1,h.2⟩
  obtain ⟨d,norm,plus,minus⟩ := spherical_hull_long_chord (convex_contactSet cf p) hs small
  have xc : x ∈ contactSet univ f p := ⟨trivial,hp⟩
  have a := contact_intercept plus xc
  have b := contact_intercept minus xc
  simp only [map_add,map_sub] at a b
  exact ⟨d,norm,by linarith⟩

theorem uniform_partner_midpoint_on_chord (i : Fin 4) (K L J : Body 4) {R : ℝ} (hR : 0<R)
    (ext : gnomonic i 0 ∈ extremeDirections (![K,L,J] : Fin 3 → Body 4))
    (zero : (mixedAreaMeasure (![K,L,J] : Fin 3 → Body 4)).toMeasure (gnomonic i '' ball 0 R)=0) :
    let T := Submodule.span ℝ (symmetricFlatDirections (chartFunction i K) 0)
    let f := chartFunction i L
    ∀ x ∈ T, x ∈ ball 0 (R/2) → ∃ d : Space 3, ‖d‖=(R/2)/4 ∧ f (x+d)+f (x-d)=2*f x := by
  intro T f x hx near
  have room : x ∈ ball (0 : Space 3) R := ball_subset_ball (by linarith) near
  have atX := null_chord_partner_simplex i K L J hR ext zero x hx room
  obtain ⟨k,_,_,v,_,pts,rel,face⟩ := atX.2.2.2 (R/2) (by positivity) (by linarith [mem_ball_zero_iff.mp near])
  have cv := convexOn_chartFunction i L
  obtain ⟨p,hp⟩ := subgradOn_nonempty isOpen_univ cv (mem_univ x)
  let C := contactSet univ f p
  have hull : x ∈ convexHull ℝ (sphere x (R/2) ∩ C) := by
    refine convexHull_mono ?_ (intrinsicInterior_subset rel)
    rintro _ ⟨j,rfl⟩
    exact ⟨(pts j).1,(face p hp (subset_convexHull ℝ _ (mem_range_self j))).1⟩
  obtain ⟨d,norm,plus,minus⟩ := spherical_hull_long_chord (convex_contactSet cv p) (by positivity) hull
  have xc : x ∈ C := ⟨trivial,hp⟩
  have a := contact_intercept plus xc
  have b := contact_intercept minus xc
  simp only [map_add,map_sub] at a b
  exact ⟨d,norm,by linarith⟩

end AFEquality.Extrusion
