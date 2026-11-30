/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledStripSections

/-! A nonplanar strip with transverse sections contains a relatively open
piece of the very quadric on which its full odd lines lie. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Metric Filter Module
open scoped Topology

theorem open_quadric_from_rectangle_sections (y e : Space 3) (eu : ‖e‖=1) (D : ℝ → Space 3)
    {δ : ℝ} (dp : 0<δ) (du : ∀ s∈Ioo (-δ) δ, ‖D s‖=1)
    (select : ∀ {a b c d : ℝ}, a<b → c<d → Ioo a b ⊆ Ioo (-δ) δ → Ioo c d ⊆ Ioo (-δ) δ →
      Nonempty (TransverseGraph (fun s => y+s • e) D (Ioo a b) (Ioo c d)))
    (twist : ∀ {a b : ℝ}, a<b → Ioo a b ⊆ Ioo (-δ) δ →
      ∀ H : Submodule ℝ Homogeneous, finrank ℝ H≤3 →
        ∃ s∈Ioo a b, ∃ z∈affineLine (y+s • e) (D s), (z,1)∉H) :
    let B := fun p : ℝ × ℝ => y+p.1 • e+p.2 • D p.1
    ∃ l h s₀ : ℝ, l<h ∧ Ioo l h ⊆ Ioo (-δ) δ ∧ s₀∈Ioo l h ∧
      ∃ (T : Transformation) (O : Set (Space 3)), IsOpen O ∧ y+s₀ • e∈O ∧
        (∀ s∈Ioo l h, ∀ t : ℝ, splitForm (T (y+s • e+t • D s,1))=0) ∧
        ∀ x∈O, splitForm (T (x,1))=0 → x∈B '' (Ioo l h ×ˢ Ioo (-δ) δ) := by
  intro B
  have nonzero {v : Space 3} (n : ‖v‖=1) : v≠0 := fun hv => by simpa [hv] using n
  obtain ⟨l,h,lh,sub,A,V,Ay,Ve,nz,comp,hits⟩ :=
    ordered_sections_of_rectangles y e (nonzero eu) D dp (fun s hs => nonzero (du s hs)) select twist
  let s₀ := (l+h)/2
  have ss : s₀∈Ioo l h := ⟨by dsimp [s₀]; linarith,by dsimp [s₀]; linarith⟩
  let ρ := min (δ/3) (min (s₀-l) (h-s₀))
  have rp : 0<ρ := lt_min (by positivity) (lt_min (sub_pos.mpr ss.1) (sub_pos.mpr ss.2))
  have small : ρ≤δ/3 := min_le_left ..
  let p := y+s₀ • e
  let U := ball p ρ
  let W := B '' (Ioo l h ×ˢ Ioo (-δ) δ)
  have base : p∈affineLine (A 0) (V 0) := ⟨s₀,by simp [Ay,Ve,p]⟩
  have distS (s : ℝ) : dist (y+s • e) p=|s-s₀| := by
    simp only [p,dist_eq_norm,add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs,eu,mul_one]
  have sweep (b) (hb : b∈U ∩ affineLine (A 0) (V 0)) : ∃ v : Space 3, v≠0 ∧
      (∀ i, (affineLine b v ∩ affineLine (A i) (V i)).Nonempty) ∧ U ∩ affineLine b v ⊆ W := by
    obtain ⟨nb,s,be⟩ := hb
    rw [Ay,Ve] at be
    subst b
    have close := mem_ball.mp nb
    rw [distS] at close
    obtain ⟨left,right⟩ := abs_lt.mp close
    have sl : ρ≤s₀-l := (min_le_right ..).trans (min_le_left ..)
    have sr : ρ≤h-s₀ := (min_le_right ..).trans (min_le_right ..)
    have si : s∈Ioo l h := ⟨by linarith,by linarith⟩
    refine ⟨D s,nonzero (du s (sub si)),hits s si,?_⟩
    rintro x ⟨xb,t,rfl⟩
    have distT : dist (y+s • e+t • D s) (y+s • e)=|t| := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,du s (sub si),mul_one]
    have bound := dist_triangle (y+s • e+t • D s) p (y+s • e)
    rw [distT,dist_comm p,distS] at bound
    have td : |t|<δ := by linarith [mem_ball.mp xb,small]
    exact ⟨(s,t),⟨si,abs_lt.mp td⟩,rfl⟩
  obtain ⟨T,O,op,po,_,_,lines,patch⟩ := open_quadric_and_lines_from_transversals A V nz comp
    isOpen_ball (mem_ball_self rp) base sweep
  exact ⟨l,h,s₀,lh,sub,ss,T,O,op,po,
    fun s si t => lines _ _ (nonzero (du s (sub si))) (hits s si) _ ⟨t,rfl⟩,patch⟩

end AFEquality.RuledQuadric
