/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RawGridQuadricPatch
import AFEquality.RuledStripExtraction

/-! The case of three distinct rulings. Once the first partner has
selected a quadric, one segment of the second partner on the same
open strip gives three intrinsic quadric germs at its midpoint. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter Module RuledQuadric
open scoped Topology

/-- In a no-gap window with empty extreme interior, a grid cannot have
three pairwise distinct flat lines everywhere on its image. -/
theorem ExtremeRulingGrid.not_all_distinct {Ω G R r δ y} (P : ExtremeRulingGrid Ω G r δ y)
    (S : GapNullBall Ω G 0 R) (room : 3*r≤R) (dp : 0<δ)
    (empty : interior ({z | extremeOn Ω G z}∩ball (0 : Space 3) r)=∅)
    (noGap : ∀ x∈ball (0 : Space 3) r, extremeOn Ω G x → ∀ j z, z∈ball (0 : Space 3) r →
      z∈gapRuling Ω (G j) x → extremeOn Ω G z)
    (distinct : ∀ z∈ball (0 : Space 3) r, extremeOn Ω G z →
      Function.Injective (fun j => gapFlatSpace Ω (G j) z)) : False := by
  let dir (s : ℝ) := (P.odd s).val
  let stem (s : ℝ) := y+s • P.base.val
  let B (p : ℝ × ℝ) := P.point p.1 p.2
  have rr : r≤R := by linarith [S.positive]
  have nested := ball_subset_ball (x:=(0 : Space 3)) rr
  have quad : P.quadricSubstrip := by
    apply P.quadricSubstrip_of_rectangle_segments S rr dp
    · intro a b c d ab cd left right
      have first := left.trans Ioo_subset_Icc_self
      have second := right.trans Ioo_subset_Icc_self
      exact P.rectangle_section S room dp.le isOpen_ball nested empty (fun x hx ex => noGap x hx ex 1)
        ab cd first second (fun _ hs _ ht => (P.extreme _ (first hs) _ (second ht)).2)
    · exact P.nonplanar_odd_lines S room dp
  obtain ⟨J,M,⟨s₀,sm⟩,sub,germ⟩ := quad
  obtain ⟨a,b,mid,within⟩ := mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds sm)
  let I := Ioo (-δ) δ
  let K := Ioo a b ×ˢ I
  have ar := mid.1.trans mid.2
  have first := within.trans (interior_subset.trans sub)
  have pos : -δ<δ := by linarith
  have physical {q} (hq : q∈K) : B q∈{z | extremeOn Ω G z}∩ball 0 r :=
    P.extreme q.1 (first hq.1) q.2 (Ioo_subset_Icc_self hq.2)
  have cdir : ContinuousOn dir (Ioo a b) :=
    continuous_subtype_val.comp_continuousOn (P.odd_continuous.mono first)
  have cB : ContinuousOn B K :=
    (continuous_const.continuousOn.add (continuous_fst.continuousOn.smul continuous_const.continuousOn)).add
      (continuous_snd.continuousOn.smul (cdir.comp continuous_fst.continuousOn (fun _ h => h.1)))
  have iB : InjOn B K := by
    intro q hq q' hq' eq
    obtain ⟨e,f⟩ := (P.point_eq_iff S room dp.le (first hq.1) (Ioo_subset_Icc_self hq.2)
      (first hq'.1) (Ioo_subset_Icc_self hq'.2)).mp eq
    exact Prod.ext e f
  have cross (q : ℝ × ℝ) (hq : q∈K) : dir q.1∉gapFlatSpace Ω (G 2) (B q) := by
    intro mem
    have odd := P.odd_span_on_grid S room dp (first hq.1) (Ioo_subset_Icc_self hq.2)
    have rank := (S.flat_chord (nested (physical hq).2) (physical hq).1 2).1
    have nz : (P.odd q.1).val≠0 := by
      intro eq; simpa [eq] using mem_sphere_zero_iff_norm.mp (P.odd q.1).property
    have other : ℝ ∙ dir q.1=gapFlatSpace Ω (G 2) (B q) := Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem ..).mpr mem) (by rw [rank,finrank_span_singleton nz])
    exact (distinct _ (physical hq).2 (physical hq).1).ne (by decide : (0:Fin 3)≠2) (odd.trans other)
  obtain ⟨_,z,⟨q,hq,rfl⟩,v,vIn,stroke⟩ := transverse_section_in_open_rectangle S isOpen_ball nested empty 2
    (fun x hx ex => noGap x hx ex 2) stem dir ar pos cB iB (fun _ h => physical h) cross
  have root {z} (hz : z∈B '' K) : splitForm (M (z,1))=0 := by
    obtain ⟨u,hu,rfl⟩ := hz
    simpa [B,ExtremeRulingGrid.point] using (germ u.1 (within hu.1) u.2 hu.2).self_of_nhds
  obtain ⟨i,j,ne,eq⟩ := pair_of_dense_quadric_segments S (nested (physical hq).2) (physical hq).1 M (by
    intro j
    apply subset_closure
    refine ⟨(physical hq).1,?_⟩
    fin_cases j
    · refine ⟨P.odd q.1,?_,?_⟩
      · change (P.odd q.1).val∈gapFlatSpace Ω (G 0) (B q)
        rw [show gapFlatSpace Ω (G 0) (B q)=ℝ ∙ (P.odd q.1).val from
          P.odd_span_on_grid S room dp (first hq.1) (Ioo_subset_Icc_self hq.2)]
        exact Submodule.mem_span_singleton_self _
      · have ct : Continuous (fun t : ℝ => q.2+t) := continuous_const.add continuous_id
        have near := (ct.tendsto 0) (isOpen_Ioo.mem_nhds (show q.2+0∈Ioo (-δ) δ from by rw [add_zero]; exact hq.2))
        filter_upwards [near] with t ht
        apply root
        refine ⟨(q.1,q.2+t),⟨hq.1,ht⟩,?_⟩
        change stem q.1+(q.2+t) • dir q.1=(stem q.1+q.2 • dir q.1)+t • dir q.1
        rw [add_smul]; abel
    · exact ⟨P.double q.1 q.2,P.double_mem _ (first hq.1) _ (Ioo_subset_Icc_self hq.2),
        germ _ (within hq.1) _ hq.2⟩
    · exact ⟨v,vIn,stroke.mono (fun _ h => root h)⟩)
  exact ne (distinct _ (physical hq).2 (physical hq).1 eq)

end AFEquality.Parabolic
