/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NormalFormSegmentFiber
import AFEquality.RulingGapOrientedUnits

/-! The segment lemma for the flat lines of a null ball. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Metric Filter Cubical Module Parabolic
open scoped Topology Affine

private theorem small_rectangle {b : (Fin 2 → ℝ) → Space 3}
    (cb : ContinuousOn b (cube (Fin 2))) {ε : ℝ} (ep : 0<ε) :
    ∃ (h : (Fin 2 → ℝ) → (Fin 2 → ℝ)), Continuous h ∧ Function.Injective h ∧
      MapsTo h (cube (Fin 2)) (cube (Fin 2)) ∧ MapsTo (b ∘ h) (cube (Fin 2)) (ball (b 0) ε) := by
  have zero : (0 : Fin 2 → ℝ)∈cube (Fin 2) := mem_cube.mpr (by intro i; norm_num)
  obtain ⟨δ,dp,near⟩ := Metric.continuousWithinAt_iff.mp (cb 0 zero) ε ep
  let k := min 1 (δ/2)
  have kp : 0<k := lt_min zero_lt_one (half_pos dp)
  have k1 : k≤1 := min_le_left ..
  have kd : k<δ := (min_le_right ..).trans_lt (half_lt_self dp)
  have norm {v} (hv : v∈cube (Fin 2)) : ‖v‖≤1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => abs_le.mpr (mem_cube.mp hv i))
  have size {v} (hv : v∈cube (Fin 2)) : ‖k • v‖≤k := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos kp]
    simpa using mul_le_mul_of_nonneg_left (norm hv) kp.le
  have maps : MapsTo (fun v : Fin 2 → ℝ => k • v) (cube (Fin 2)) (cube (Fin 2)) := by
    intro v hv
    exact mem_cube.mpr (fun i => abs_le.mp ((norm_le_pi_norm (k • v) i).trans ((size hv).trans k1)))
  refine ⟨fun v => k • v,continuous_id.const_smul k,smul_right_injective _ kp.ne',maps,?_⟩
  intro v hv
  exact near (maps hv) (by simpa only [dist_zero_right] using (size hv).trans_lt kd)

/-- For every embedded compact rectangle in the extreme set, every entry
with no gaps in the open window has a nondegenerate segment in the image.
Its affine ruling equals the endpoint line everywhere on the segment. -/
theorem segment_in_extreme_rectangle {Ω F a R} (S : GapNullBall Ω F a R)
    {U : Set (Space 3)} (op : IsOpen U) (inside : U ⊆ ball a R)
    (empty : interior ({z | extremeOn Ω F z} ∩ U)=∅)
    (j : Fin 3) (noGap : ∀ x∈U, extremeOn Ω F x → ∀ z∈U, z∈gapRuling Ω (F j) x → extremeOn Ω F z)
    (b : (Fin 2 → ℝ) → Space 3) (cb : ContinuousOn b (cube (Fin 2)))
    (ib : InjOn b (cube (Fin 2))) (image : MapsTo b (cube (Fin 2)) ({z | extremeOn Ω F z}∩U)) :
    ∃ p q : Space 3, p≠q ∧ segment ℝ p q ⊆ b '' cube (Fin 2) ∧
      ∀ z∈segment ℝ p q, gapRuling Ω (F j) z=line[ℝ,p,q] := by
  let E := {z | extremeOn Ω F z}
  let A := gapFlatSpace Ω (F j)
  let x := b 0
  have zero : (0 : Fin 2 → ℝ)∈cube (Fin 2) := mem_cube.mpr (by intro i; norm_num)
  have atX : x∈E∩U := image zero
  have hx := inside atX.2
  let v := gapUnit (A x)
  have rank := (S.flat_chord hx atX.1 j).1
  have nz (u : Sphere 3) : u.val≠0 := by intro e; simpa [e] using mem_sphere_zero_iff_norm.mp u.property
  have span : ℝ ∙ v.val=A x := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr (gapUnit_mem rank)) (by rw [finrank_span_singleton (nz v)]; exact rank.le)
  obtain ⟨k,hk⟩ : ∃ k : Fin 3, v.val k≠0 := by
    by_contra! all
    exact nz v (by ext i; exact all i)
  have valid (u : Sphere 3) (hu : u.val∈A x) : u.val k≠0 := by
    obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp (span.symm ▸ hu)
    have cn : c≠0 := by rintro rfl; exact nz u (by simpa using eq.symm)
    rw [← eq,PiLp.smul_apply,smul_eq_mul]; exact mul_ne_zero cn hk
  have chart := S.direction_continuity hx atX.1 j
    (isOpen_ne_fun ((PiLp.continuous_apply 2 _ k).comp continuous_subtype_val) continuous_const) valid
  obtain ⟨ρ,hρ,near⟩ := Metric.mem_nhds_iff.mp (chart.and (op.mem_nhds atX.2))
  let ε := min ρ (R-dist x a)/4
  have ep : 0<ε := div_pos (lt_min hρ (sub_pos.mpr hx)) (by norm_num)
  have roomU : 2*ε<ρ := by dsimp [ε]; linarith [min_le_left ρ (R-dist x a)]
  have roomB : 2*ε<R-dist x a := by dsimp [ε]; linarith [min_le_right ρ (R-dist x a),mem_ball.mp hx]
  obtain ⟨h,ch,ih,mh,bh⟩ := small_rectangle cb ep
  let B := b ∘ h
  let D (z) := orientedRulingUnit (A z) k
  have atB {u} (hu : u∈cube (Fin 2)) : B u∈E∩U := image (mh hu)
  have ballB {u} (hu : u∈cube (Fin 2)) : dist (B u) x<ε := bh hu
  have closeB {u} (hu : u∈cube (Fin 2)) : B u∈ball x ρ := mem_ball.mpr (by linarith [ballB hu])
  have cB : ContinuousOn B (cube (Fin 2)) := cb.comp ch.continuousOn mh
  have iB : InjOn B (cube (Fin 2)) := fun _ hu _ hv eq => ih (ib (mh hu) (mh hv) eq)
  have cD : ContinuousOn (D ∘ B) (cube (Fin 2)) := by
    intro u hu
    exact (S.oriented_unit_continuous (inside (atB hu).2) (atB hu).1 j k
      ((near (closeB hu)).1 (atB hu).1)).comp (cB u hu) (fun _ hz => (atB hz).1)
  have dir {u} (hu : u∈cube (Fin 2)) : (D (B u)).val∈A (B u) :=
    orientedRulingUnit_mem (S.flat_chord (inside (atB hu).2) (atB hu).1 j).1 k
  have along {u} (hu : u∈cube (Fin 2)) {t} (ht : t∈Icc (-ε) ε) :
      let z := B u+t • (D (B u)).val
      z∈E∩U ∧ A z=A (B u) := by
    intro z
    have line : z∈gapRuling Ω (F j) (B u) := AffineSubspace.mem_mk'.mpr
      (by simpa [z] using (A (B u)).smul_mem t (dir hu))
    have distZ : dist z (B u)≤ε := by
      rw [dist_eq_norm,show z-B u=t • (D (B u)).val by simp [z],norm_smul,
        mem_sphere_zero_iff_norm.mp (D (B u)).property,mul_one]; exact abs_le.mpr ht
    have inU : z∈U := (near (mem_ball.mpr (by linarith [dist_triangle z (B u) x,ballB hu] : dist z x<ρ))).2
    have close : dist z (B u)<R-dist (B u) a := by linarith [dist_triangle (B u) x a,ballB hu]
    exact ⟨⟨noGap _ (atB hu).2 (atB hu).1 _ inU line,inU⟩,
      ((S.flat_chord (inside (atB hu).2) (atB hu).1 j).2.choose_spec _ line close).1⟩
  obtain ⟨p,q,ne,sub,axes⟩ := segment_of_swept_cube B (D ∘ B) A cB iB cD ep
    (fun u hu => (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr (dir hu))
      (by rw [finrank_span_singleton (nz (D (B u)))]; exact (S.flat_chord (inside (atB hu).2) (atB hu).1 j).1.le)).symm)
    (fun _ hu _ ht => (along hu ht).2) (by
      apply subset_empty_iff.mp; rw [← empty]
      exact interior_mono (by rintro _ ⟨u,hu,t,ht,rfl⟩; exact (along hu ht).1))
  refine ⟨p,q,ne,sub.trans (by rintro _ ⟨u,hu,rfl⟩; exact ⟨_,mh hu,rfl⟩),?_⟩
  intro z hz
  have mem : z∈line[ℝ,p,q] := (line[ℝ,p,q]).convex.segment_subset
    (left_mem_affineSpan_pair ..) (right_mem_affineSpan_pair ..) hz
  have direction : (line[ℝ,p,q]).direction=ℝ ∙ (q-p) := by rw [direction_affineSpan,vectorSpan_pair_rev]; rfl
  change AffineSubspace.mk' z (A z)=_
  rw [axes z hz,← direction]; exact AffineSubspace.mk'_eq mem

end AFEquality.RuledQuadric
