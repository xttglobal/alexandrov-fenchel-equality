/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawAdapted
import AFEquality.GapLengthCallback
import AFEquality.RulingGapNormalizedNoGaps

/-! The uniform gap bound in the original ruling directions. Both page
orientations share one radius throughout a neighborhood of the marked point. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module RuledQuadric
open scoped Topology RealInnerProductSpace

/-- Plane variation supplies accumulation in the signed arclength trace. -/
theorem GapNullBall.accumulation_in_ruling_frame {Ω F b R} (S : GapNullBall Ω F b R)
    (vary : GapRulingPlaneVariation) {p : Space 3} (pi : p∈ball b R) (ep : extremeOn Ω F p)
    (j k : Fin 3) (different : gapFlatSpace Ω (F j) p ≠ gapFlatSpace Ω (F k) p)
    (v : Sphere 3) (vj : v.val∈gapFlatSpace Ω (F j) p) :
    p∈closure (({z | extremeOn Ω F z} ∩ range (fun t : ℝ => p+t • v.val)) \ {p}) := by
  apply Metric.mem_closure_iff.mpr
  intro δ pos
  obtain ⟨z,near,line,ext,ne⟩ := vary S pi ep j k different δ pos
  have member : z-p∈gapFlatSpace Ω (F j) p := AffineSubspace.mem_mk'.mp line
  rw [← gap_unit_span (S.flat_chord pi ep j).1 vj] at member
  obtain ⟨s,eq⟩ := Submodule.mem_span_singleton.mp member
  exact ⟨z,⟨⟨ext,⟨s,by change p+s • v.val=z; rw [eq]; abel⟩⟩,
    fun h => ne (congrArg (gapTangentPlane Ω F j k) (mem_singleton_iff.mp h))⟩,
    (dist_comm z p) ▸ mem_ball.mp near⟩

/-- A common choice of chart functions and scales gives the full
input of `ruling_longGap_callback` at every nearby extreme end. -/
theorem GapRulingWindow.uniform_gap_ends {Ω F b R} {S : GapNullBall Ω F b R} (W : GapRulingWindow S)
    (base : extremeOn Ω F b) (vary : GapRulingPlaneVariation) {L : ℝ} (lp : 0<L)
    (returns : ∀ ℓ : ℝ, 0<ℓ → ℓ≤L → ∃ c : ℝ, 0<c ∧ ∀ x∈ball b c, extremeOn Ω F x →
      ∀ (j : Fin 3) (v : Sphere 3), v.val∈gapFlatSpace Ω (F j) x →
      ∃ t∈Ioo 0 ℓ, extremeOn Ω F (x+t • v.val)) :
    ∃ (G : Fin 3 → Space 3 → ℝ) (ρ ℓ : ℝ), (∀ i, EqOn (G i) (F i) (closedBall b R)) ∧
      0<ρ ∧ 0<ℓ ∧ ∀ p∈ball b ρ, extremeOn Ω F p → ∀ (j : Fin 3) (v : Sphere 3),
        v.val∈gapFlatSpace Ω (F j) p →
        Nonempty (RulingGapEnd G {z | extremeOn Ω F z} p v ρ W.edgeRadius ℓ) := by
  let i₀ := W.permutation 0
  let i₁ := W.permutation 1
  have distinct := (W.labels b (mem_ball_self W.positive) base).2
  obtain ⟨δ₀,d₀,angle₀⟩ := S.page_angles (mem_ball_self S.positive) base i₀ i₁ distinct
  obtain ⟨δ₁,d₁,angle₁⟩ := S.page_angles (mem_ball_self S.positive) base i₁ i₀ distinct.symm
  let κ := min W.radius (min δ₀ δ₁)/2
  have kp : 0<κ := half_pos (lt_min W.positive (lt_min d₀ d₁))
  have kl : κ<min W.radius (min δ₀ δ₁) := half_lt_self (lt_min W.positive (lt_min d₀ d₁))
  have kw := kl.trans_le (min_le_left ..)
  have kd₀ := (kl.trans_le (min_le_right ..)).trans_le (min_le_left ..)
  have kd₁ := (kl.trans_le (min_le_right ..)).trans_le (min_le_right ..)
  let ℓ := min L (min (κ/4) (W.edgeRadius/8))
  have len : 0<ℓ := lt_min lp (lt_min (div_pos kp (by norm_num)) (div_pos W.edgeRadius_pos (by norm_num)))
  have lk : ℓ≤κ/4 := (min_le_right ..).trans (min_le_left ..)
  have lw : ℓ≤W.edgeRadius/8 := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨c,cp,back⟩ := returns ℓ len (min_le_left ..)
  let η := min c (κ/8)
  have ηp : 0<η := lt_min cp (by positivity)
  have ηk : η≤κ/8 := min_le_right ..
  let ρ := η/4
  have ρp : 0<ρ := by dsimp [ρ]; positivity
  let h := min (ρ/4) (W.edgeRadius/5)
  have hp : 0<h := lt_min (by positivity) (div_pos W.edgeRadius_pos (by norm_num))
  have small : h≤η/16 := (min_le_left (ρ/4) (W.edgeRadius/5)).trans (by dsimp [ρ]; linarith)
  obtain ⟨G,cv,agree,ext⟩ := S.global_entries
  have cont (i) := continuousOn_univ.mp ((cv i).continuousOn isOpen_univ)
  refine ⟨G,ρ,ℓ,agree,ρp,len,?_⟩
  intro p pi ep j₀ v vj₀
  have near : dist p b<η/4 := pi
  have pκ : p∈closedBall b κ := mem_closedBall.mpr (by linarith)
  have pw := closedBall_subset_ball kw pκ
  have piR := W.inside pw
  have pc : p∈ball b c := mem_ball.mpr (by linarith [show η≤c from min_le_left ..])
  have choosePair : ∃ j k : Fin 3, ((j=i₀ ∧ k=i₁) ∨ (j=i₁ ∧ k=i₀)) ∧ v.val∈gapFlatSpace Ω (F j) p := by
    obtain ⟨i,rfl⟩ := W.permutation.surjective j₀
    fin_cases i
    · exact ⟨i₀,i₁,Or.inl ⟨rfl,rfl⟩,vj₀⟩
    · exact ⟨i₁,i₀,Or.inr ⟨rfl,rfl⟩,vj₀⟩
    · exact ⟨i₁,i₀,Or.inr ⟨rfl,rfl⟩,(W.labels p pw ep).1.symm ▸ vj₀⟩
  obtain ⟨j,k,kinds,vj⟩ := choosePair
  have diff : gapFlatSpace Ω (F j) p≠gapFlatSpace Ω (F k) p := by
    rcases kinds with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (W.labels p pw ep).2
    · exact (W.labels p pw ep).2.symm
  let w := gapUnit (gapFlatSpace Ω (F k) p)
  have wk : w.val∈gapFlatSpace Ω (F k) p := gapUnit_mem (S.flat_chord piR ep k).1
  let nw : Sphere 3 := ⟨-w.val,mem_sphere_zero_iff_norm.mpr (by rw [norm_neg,mem_sphere_zero_iff_norm.mp w.property])⟩
  have nwk : nw.val∈gapFlatSpace Ω (F k) p := (gapFlatSpace Ω (F k) p).neg_mem wk
  let E := {z | extremeOn Ω F z}
  have frame (j k : Fin 3) (jk : (j=i₀ ∧ k=i₁) ∨ (j=i₁ ∧ k=i₀)) (a d : Sphere 3)
      (ak : a.val∈gapFlatSpace Ω (F k) p) (dj : d.val∈gapFlatSpace Ω (F j) p)
      (q : ℝ) (pos : 0<q) (miss : Disjoint (Ioo 0 q) (rulingExtremeTrace E p d.val)) :
      Nonempty (RulingPageCoordinates G E p a.val h) := by
    apply W.adapted_page vary j k jk hp small ηk kw (min_le_right ..) lw lk G cont
      (fun i => (agree i).mono ball_subset_closedBall) (fun z hz ez => (ext z hz).mpr ez)
      (fun x hx ex => back x (ball_subset_ball (show η≤c from min_le_left ..) hx) ex j)
      near ep a d ak dj
    · intro z hz ez
      rcases jk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact angle₁ p (closedBall_subset_ball kd₁ pκ) ep z (closedBall_subset_ball kd₁ hz) ez a d ak dj
      · exact angle₀ p (closedBall_subset_ball kd₀ pκ) ep z (closedBall_subset_ball kd₀ hz) ez a d ak dj
    · exact ⟨q,pos,fun t ht => disjoint_left.mp miss ht⟩
  have directions (d) (hd : d∈({v.val,w.val,-w.val} : Set (Space 3))) :
      ∃ (u : Sphere 3) (i : Fin 3), u.val=d ∧ u.val∈gapFlatSpace Ω (F i) p := by
    rcases hd with eq|eq|eq
    · exact ⟨v,j,eq.symm,vj⟩
    · exact ⟨w,k,eq.symm,wk⟩
    · exact ⟨nw,k,(mem_singleton_iff.mp eq).symm,nwk⟩
  refine ⟨⟨w,S.accumulation_in_ruling_frame vary piR ep j k diff v vj,?_,?_,?_⟩⟩
  · intro d hd
    obtain ⟨u,i,rfl,ui⟩ := directions d hd
    have nz : u.val≠0 := by intro e; simpa [e] using mem_sphere_zero_iff_norm.mp u.property
    apply S.closed_trace piR ep i ui nz isClosed_Icc
    intro t ht
    have distEq : dist (p+t • u.val) p=t := by
      simp [dist_eq_norm,norm_smul,abs_of_nonneg ht.1,mem_sphere_zero_iff_norm.mp u.property]
    rw [distEq]
    linarith [ht.2,W.small,mem_ball.mp pw]
  · intro d hd
    obtain ⟨u,i,rfl,ui⟩ := directions d hd
    obtain ⟨t,ht,ret⟩ := back p pc ep i u ui
    exact ⟨t,ht,ret⟩
  · intro d a orient q hq miss
    have kj : (k=i₀ ∧ j=i₁) ∨ (k=i₁ ∧ j=i₀) := kinds.elim (fun e => Or.inr e.symm) (fun e => Or.inl e.symm)
    rcases orient with ⟨rfl,rfl⟩|⟨hd,rfl⟩
    · exact frame j k kinds w v wk vj q hq.1.1 miss
    · rcases hd with rfl|rfl
      · exact frame k j kj v w vj wk q hq.1.1 miss
      · exact frame k j kj v nw vj nwk q hq.1.1 miss

/-- Null-ball geometry and uniform short returns give the local
hypothesis of the gap-propagation theorem. -/
theorem GapRulingWindow.uniform_local_gap_bound {Ω F b R} {S : GapNullBall Ω F b R} (W : GapRulingWindow S)
    (base : extremeOn Ω F b) (vary : GapRulingPlaneVariation) {L : ℝ} (lp : 0<L)
    (returns : ∀ ℓ : ℝ, 0<ℓ → ℓ≤L → ∃ c : ℝ, 0<c ∧ ∀ x∈ball b c, extremeOn Ω F x →
      ∀ (j : Fin 3) (v : Sphere 3), v.val∈gapFlatSpace Ω (F j) x →
      ∃ t∈Ioo 0 ℓ, extremeOn Ω F (x+t • v.val)) :
    localRulingGapBound Ω F b := by
  obtain ⟨G,ρ,ℓ,_,ρp,_,all⟩ := W.uniform_gap_ends base vary lp returns
  refine ⟨ρ,min (ρ/4) (W.edgeRadius/5),ρp,lt_min (by positivity) (div_pos W.edgeRadius_pos (by norm_num)),?_⟩
  intro p pi ep j v vj initial
  obtain ⟨endData⟩ := all p pi ep j v vj
  exact ruling_gap_length_in_chart v endData.partner ρp W.edgeRadius_pos endData.perfect
    endData.closed endData.returns endData.frames initial

end AFEquality.Parabolic
