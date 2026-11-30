/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.AlignedChartDisk
import AFEquality.PartnerLongChord
import AFEquality.NullChordDichotomy

/-! In the original domain, if all partner flats on a base
ruling lie in the plane of the two distinct rulings, then the partner
flats lie in that plane throughout a relative disk. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module Extrusion RuledQuadric

private theorem unit_generator (T : Submodule ℝ (Space 3)) (rank : finrank ℝ T=1) :
    ∃ v : Sphere 3, ℝ ∙ v.val=T := by
  letI : Nontrivial T := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨w,norm⟩ := exists_norm_eq T (zero_le_one : (0:ℝ)≤1)
  let v : Sphere 3 := ⟨w,mem_sphere_zero_iff_norm.mpr norm⟩
  have ne : v.val≠0 := fun e => by simpa [e] using mem_sphere_zero_iff_norm.mp v.property
  exact ⟨v,Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr w.property)
    (by rw [rank,finrank_span_singleton ne])⟩

theorem GapNullBall.tangent_plane_of_aligned {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x ∈ ball a R) (ex : extremeOn Ω F x) (j k : Fin 3)
    (different : gapFlatSpace Ω (F j) x ≠ gapFlatSpace Ω (F k) x) (H : Submodule ℝ (Space 3))
    (span : H=gapFlatSpace Ω (F j) x ⊔ gapFlatSpace Ω (F k) x)
    (aligned : ∃ ρ>0, ∀ y ∈ ball x ρ, y ∈ gapRuling Ω (F j) x → gapFlatSpace Ω (F k) y ≤ H) :
    ∃ δ>0, ∀ y ∈ ball x δ, y-x ∈ H → gapFlatSpace Ω (F k) y ≤ H := by
  classical
  let T := gapFlatSpace Ω (F j) x
  let U := gapFlatSpace Ω (F k) x
  have rj := (S.flat_chord hx ex j).1
  have rk := (S.flat_chord hx ex k).1
  obtain ⟨d,sd⟩ := unit_generator T rj
  obtain ⟨v,sv⟩ := unit_generator U rk
  have dv : d.val ∉ U := by
    intro mem
    have h : T≤U := by rw [← sd]; exact (Submodule.span_singleton_le_iff_mem ..).mpr mem
    exact different (Submodule.eq_of_le_of_finrank_le h (rk.trans rj.symm).le)
  have vd : v.val ∉ T := by
    intro mem
    have h : U≤T := by rw [← sv]; exact (Submodule.span_singleton_le_iff_mem ..).mpr mem
    exact different (Submodule.eq_of_le_of_finrank_le h (rj.trans rk.symm).le).symm
  obtain ⟨u,uz,ud⟩ := flat_coordinate_normal U dv
  obtain ⟨q,qz,qv⟩ := flat_coordinate_normal T vd
  have dt : d.val ∈ T := sd ▸ Submodule.mem_span_singleton_self d.val
  have vu : v.val ∈ U := sv ▸ Submodule.mem_span_singleton_self v.val
  have coords (z) (hz : z ∈ H) : u z • d.val+q z • v.val=z := by
    obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp (show z ∈ T ⊔ U from span ▸ hz)
    obtain ⟨α,rfl⟩ := Submodule.mem_span_singleton.mp (sd.symm ▸ ha)
    obtain ⟨β,rfl⟩ := Submodule.mem_span_singleton.mp (sv.symm ▸ hb)
    rw [← eq]; simp [ud,qv,uz _ vu,qz _ dt]
  obtain ⟨ρ,rp,align⟩ := aligned
  let r := R-dist x a
  have hr : 0<r := sub_pos.mpr hx
  let i : Fin 4 := 0
  obtain ⟨B⟩ := S.centered_chart i x hr (by dsimp [r]; linarith)
  let C := B.bodies
  have ne : j≠k := by rintro rfl; exact different rfl
  obtain ⟨σ,j0,k1⟩ := exists_perm_first_two j k ne
  let M : Fin 3 → Body 4 := ![C j,C k,C (σ 2)]
  have perm : C ∘ σ=M := by funext l; fin_cases l <;> simp [M,j0,k1,Function.comp_apply]
  have at0 : gnomonic i 0 ∈ extremeDirections C := (B.extremes 0 (mem_ball_self hr)).mpr (by simpa using ex)
  have ext := extreme_is_subtuple C σ.toEmbedding at0
  change gnomonic i 0 ∈ extremeDirections (C ∘ σ) at ext
  rw [perm] at ext
  have eqArea := SubspaceProduct.mixedArea_list_perm (C ∘ σ) C (σ.ofFn_comp_perm C)
  rw [perm] at eqArea
  have chord := uniform_partner_midpoint_on_chord i (C j) (C k) (C (σ 2)) hr ext (eqArea.symm ▸ B.nullity)
  have spaces (l : Fin 3) (z : Space 3) (hz : z ∈ ball 0 r) :
      Submodule.span ℝ (symmetricFlatDirections (chartFunction i (C l)) z)=gapFlatSpace Ω (F l) (x+z) := by
    rw [B.flats l z hz]; rfl
  have orig (l : Fin 3) : Submodule.span ℝ (symmetricFlatDirections (chartFunction i (C l)) 0)=gapFlatSpace Ω (F l) x := by
    simpa using spaces l 0 (mem_ball_self hr)
  have line : symmetricFlatDirections (chartFunction i (C k)) 0 ⊆ (ℝ ∙ v.val : Submodule ℝ (Space 3)) := by
    rw [sv]
    intro w hw
    change w ∈ gapFlatSpace Ω (F k) x
    rw [← orig k]
    exact Submodule.subset_span hw
  let width := min ρ (r/2)
  have wp : 0<width := lt_min rp (half_pos hr)
  obtain ⟨δ,dp,disk⟩ := aligned_chart_disk (convexOn_chartFunction i (C k)) 0 d v H u q qv coords line wp
    (show 0<(r/2)/4 by positivity) (fun s hs => by
      have norm : ‖s • d.val‖=|s| := by simp [norm_smul,mem_sphere_zero_iff_norm.mp d.property]
      have near : s • d.val ∈ ball (0 : Space 3) (r/2) := mem_ball_zero_iff.mpr (norm.trans_lt (hs.trans_le (min_le_right ..)))
      have room : s • d.val ∈ ball (0 : Space 3) r := ball_subset_ball (by linarith) near
      have base : s • d.val ∈ T := T.smul_mem s dt
      have pos : x+s • d.val ∈ ball x ρ := by rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm]; exact hs.trans_le (min_le_left ..)
      have rule : x+s • d.val ∈ gapRuling Ω (F j) x := AffineSubspace.mem_mk'.mpr (by simpa using base)
      simp only [zero_add]
      rw [spaces k _ room]
      exact ⟨align _ pos rule,chord _ ((orig j).symm ▸ base) near⟩)
  refine ⟨min δ r,lt_min dp hr,?_⟩
  intro y hy inH
  have small : y-x ∈ ball (0 : Space 3) (min δ r) := mem_ball_zero_iff.mpr (mem_ball_iff_norm.mp hy)
  have cert := disk (y-x) (ball_subset_ball (min_le_left ..) small) (by simpa using inH)
  rw [spaces k _ (ball_subset_ball (min_le_right ..) small),add_sub_cancel] at cert
  exact cert

end AFEquality.Parabolic
