/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CoarsePathEstimate
import AFEquality.TransportSelection
import AFEquality.TraceApproximation

/-! Transport of a finite space of polytopal radical traces to an arbitrary
critical tuple. The fine index is chosen after the coarse gap. -/

noncomputable section
namespace AFEquality
open Set Filter Metric Matrix MeasureTheory Finset FacetMatrix FacetMatrix.SimpleFacetChart
open scoped Topology Matrix NNReal

private theorem essential_from_critical {n k : ℕ} {C : Fin k → Body n} (hc : CriticalCollection C) :
    EssentialCollection C := by
  intro I
  rcases I.eq_empty_or_nonempty with rfl | ne
  · simp
  · exact (Nat.le_succ _).trans (hc I ne)

private theorem positive_full_pair {k : ℕ} (C : Fin k → Body (k+2)) (hc : CriticalCollection C)
    (T : Body (k+2)) (full : (interior (T : Set (Space (k+2)))).Nonempty) : 0 < afVolume T T C := by
  apply (mixedVolume_pos_iff_essentialCollection _).mpr
  apply (essentialCollection_cons_full_iff (le_refl _) _ full _).mpr
  exact (essentialCollection_cons_full_iff (by omega) _ full _).mpr (essential_from_critical hc)

private theorem total_path_mass {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : SimpleFacetChart (m+3) ι) (b : A.Basis) (P : Fin (m+1) → Body (m+3))
    (pP : ∀ i, IsPolytope (P i)) (rP : ∀ i, faceRefines A.body (P i)) :
    ∑ i, A.pathMass P i = afVolume (ballBody _) A.body P := by
  have eq := A.path_pair b P pP rP (ballBody _) A.body A.poly (.refl _)
  have mass : A.pathMass P = A.pathMatrix b P *ᵥ A.heights A.body := by
    rw [←Fin.cons_self_tail P,A.pathMatrix_cons,A.pathMass_cons b]
  rw [←mass] at eq
  simpa only [dotProduct,heights,h_unitBall,one_mul] using eq

private theorem transfer_test_error {n : ℕ} {ι : Type*} [Fintype ι] (u : ι → Sphere n)
    (w : ι → ℝ) (nn : ∀ i, 0 ≤ w i) (f v g : C(Sphere n,ℝ)) {e : ℝ} (close : dist v f ≤ e) :
    ∑ i, w i*(f (u i)-g (u i))^2 ≤ 2*e^2*(∑ i, w i)+2*(∑ i, w i*(v (u i)-g (u i))^2) := by
  simp only [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h := (ContinuousMap.dist_apply_le_dist (f:=v) (g:=f) (u i)).trans close
  rw [Real.dist_eq] at h
  have sq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at sq
  have one : (f (u i)-g (u i))^2 ≤ 2*e^2+2*(v (u i)-g (u i))^2 := by
    nlinarith only [sq,sq_nonneg (f (u i)-2*v (u i)+g (u i))]
  linarith only [mul_le_mul_of_nonneg_left one (nn i)]

private theorem centered_lipschitz {n : ℕ} (X Y R : Body n) (v w : ℝ≥0) {a : ℝ}
    (vx : ∀ x ∈ X, ‖x‖ ≤ v) (wy : ∀ y ∈ Y, ‖y‖ ≤ w) (r : ∀ x ∈ R, ‖x‖ ≤ 2)
    (small : |a| ≤ 1) : LipschitzWith (v+w+2) (fun x => h X x-h Y x-a*h R x) := by
  have lx := support_lipschitz_of_radius X v vx
  have ly := support_lipschitz_of_radius Y w wy
  have lr := support_lipschitz_of_radius R 2 (by simpa using r)
  have la := ((lipschitzWith_smul a : LipschitzWith ‖a‖₊ (fun x : ℝ => a • x)).comp lr)
  apply ((lx.vsub ly).vsub la).weaken
  apply NNReal.coe_le_coe.mp
  simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat,coe_nnnorm,Real.norm_eq_abs]
  linarith only [small]

/-- If a fixed finite-dimensional space represents all null differences at
the frozen polytopal tuples and is faithful at the limiting measure, then it
represents every null difference for the original critical tuple. -/
theorem transport_polytopal_radical {m : ℕ} (C : Fin (m+1) → Body (m+3)) (hc : CriticalCollection C)
    (V : Submodule ℝ C(Sphere (m+3),ℝ)) [FiniteDimensional ℝ V]
    (faithful : ∀ r : V, (∀ u ∈ (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support,
      r.val u = 0) → r = 0)
    (trace : ∀ Q : Fin (m+1) → Body (m+3), (∀ j, IsPolytope (Q j)) →
      (∀ I, collectionSpan Q I = collectionSpan C I) → (∀ j, IsPolytope (C j) → Q j=C j) →
      ∀ P T : Body (m+3), IsPolytope P → IsPolytope T →
      (mixedAreaMeasure (Fin.cons P Q)).toMeasure = (mixedAreaMeasure (Fin.cons T Q)).toMeasure →
      ∃ r : V, EqOn (sphereSupport P-sphereSupport T) r.val (mixedAreaMeasure (Fin.cons (ballBody _) Q)).toMeasure.support)
    (K L : Body (m+3))
    (null : (mixedAreaMeasure (Fin.cons K C)).toMeasure = (mixedAreaMeasure (Fin.cons L C)).toMeasure) :
    ∃ r : V, EqOn (sphereSupport K-sphereSupport L) r.val (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support := by
  classical
  let μ := mixedAreaMeasure (Fin.cons (ballBody _) C)
  let f := sphereSupport K-sphereSupport L
  rcases trace_agreement_or_uniform_separation V μ faithful f with done | ⟨η,ep,apart⟩
  · exact done
  obtain ⟨Y,pY,nest,_,spans,fix,limY⟩ := exists_frozen_polytopal_sequence C
  obtain ⟨X,pX,subX,_,_,_,limX⟩ := exists_nested_inscribed_polytopes K
  obtain ⟨Z,pZ,subZ,_,_,_,limZ⟩ := exists_nested_inscribed_polytopes L
  have crit (i) : CriticalCollection (Y i) := by
    intro I ne
    rw [collectionRank,spans i I]
    exact hc I ne
  have stage (i) : ∃ (S : Body (m+3)) (c : ℝ), IsPolytope S ∧ 0 < c ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : SimpleFacetChart (m+3) ι) (b : A.Basis),
        faceRefines A.body S → (∀ u : Sphere (m+3), 1 ≤ h A.body u.val ∧ h A.body u.val ≤ 2) →
        ∀ y : ι → ℝ, y ⬝ᵥ A.pathMass (Y i) = 0 → ∃ r : V,
        ∑ j, A.pathMass (Y i) j*(y j-r.val (A.normal j))^2 ≤ c*(-(y ⬝ᵥ (A.pathMatrix b (Y i) *ᵥ y))) := by
    obtain ⟨κ,ft,de,S,ref,bounds⟩ := exists_simple_frame_near_ball (Y i) (pY i) zero_lt_one
    obtain ⟨c,cp,gap⟩ := S.fixed_trace_gap (Classical.choice S.exists_basis) _ (pY i) ref
      (essential_from_critical (crit i)) (by simpa only [one_add_one_eq_two] using bounds) V
      (trace _ (pY i) (spans i) (fun j h => fix j h i))
    exact ⟨S.body,c,S.poly,cp,gap⟩
  choose S c pS cp gap using stage
  let t (i : ℕ) : ℝ := 1/(i+1:ℝ)
  have tp i : 0 < t i := by dsimp [t]; positivity
  have t1 i : t i ≤ 1 := (div_le_one (by positivity : 0 < (i:ℝ)+1)).mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) i])
  have tl : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ballpos : 0 < afVolume (ballBody _) (ballBody _) C := positive_full_pair C hc _
    ⟨0,(isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall) (mem_ball_self zero_lt_one)⟩
  choose j hj F shell distR small close energy using fun i => select_transport_frame C Y K L X Z
    pY pX pZ nest limY limX limZ ballpos null i (crit i) (S i) (pS i) (c i) (t i) (tp i)
  let R i := (F i).A.body
  let a i := transportCenter (X (j i)) (Z (j i)) (R i) (Y (j i))
  let v i := transportTest (X (j i)) (Z (j i)) (R i) (a i)
  let ν i := mixedAreaMeasure (Fin.cons (R i) (Y i))
  let b i := Classical.choice (F i).A.exists_basis
  have bounds i (u : Sphere (m+3)) : 1 ≤ h (R i) u.val ∧ h (R i) u.val ≤ 2 :=
    ⟨(shell i u).1,(shell i u).2.trans (by linarith only [t1 i])⟩
  have rl : Tendsto R atTop (𝓝 (ballBody _)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) distR tl)
  have weak : Tendsto ν atTop (𝓝 μ) := by
    apply ((continuous_mixedArea_family mixedAreaMeasure mixedAreaMeasure_represents).tendsto _).comp
    exact tendsto_pi_nhds.mpr (fun z => Fin.cases rl (tendsto_pi_nhds.mp limY) z)
  have jl : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  let mass i := afVolume (ballBody _) (R i) (Y i)
  let loss i := 2*(afVolume (ballBody _) (R i) (Y (j i))-mass i)
  let M := afVolume (ballBody _) (ballBody _) C
  have ml : Tendsto mass atTop (𝓝 M) := tendsto_af_pair tendsto_const_nhds rl limY
  have ll : Tendsto loss atTop (𝓝 0) := by
    simpa only [loss,M,Function.comp_apply,sub_self,mul_zero] using (tendsto_const_nhds (x:=(2:ℝ))).mul
      ((tendsto_af_pair (tendsto_const_nhds (x:=ballBody (m+3))) rl (limY.comp jl)).sub ml)
  obtain ⟨d,dp,near⟩ := eventually_trace_norm_lower V μ faithful
  let n := (m+3:ℝ)
  have np : 0 < n := by dsimp [n]; positivity
  let d₀ := d/n
  have hd : 0 < d₀ := div_pos dp np
  obtain ⟨U,up,uk⟩ := K.isBounded.exists_pos_norm_le
  obtain ⟨W,wp,wl⟩ := L.isBounded.exists_pos_norm_le
  let B : ℝ≥0 := ⟨U,up.le⟩+⟨W,wp.le⟩+2
  let err i := 2*(t i)^2*mass i+2*(4*t i+(20+8*mass i/d₀)*(B:ℝ)^2*loss i)
  have el : Tendsto err atTop (𝓝 0) := by
    unfold err
    convert! (((tendsto_const_nhds (x:=(2:ℝ))).mul (tl.pow 2)).mul ml).add
      ((tendsto_const_nhds (x:=(2:ℝ))).mul (((tendsto_const_nhds (x:=(4:ℝ))).mul tl).add
        ((((tendsto_const_nhds (x:=(20:ℝ))).add (((tendsto_const_nhds (x:=(8:ℝ))).mul ml).div_const d₀)).mul
          (tendsto_const_nhds (x:=(B:ℝ)^2))).mul ll))) using 1 <;> norm_num
  obtain ⟨i,sep,lower,tiny,last⟩ := ((weak.eventually apart).and ((weak.eventually near).and
    ((ll.eventually_lt_const (div_pos hd (by norm_num : (0:ℝ)<8))).and
      (el.eventually_lt_const (div_pos ep np))))).exists
  let A := (F i).A
  let source := Y (j i)
  let Q := Y i
  let w := A.pathMass Q
  let z (x : Space (m+3)) := h (X (j i)) x-h (Z (j i)) x-a i*h (R i) x
  have lip : LipschitzWith B z := centered_lipschitz _ _ _ ⟨U,up.le⟩ ⟨W,wp.le⟩
    (fun x hx => uk _ (subX _ hx)) (fun x hx => wl _ (subZ _ hx))
    (by simpa only [one_add_one_eq_two] using (shell_norm_and_distance (R i) zero_le_one (by simpa only [one_add_one_eq_two] using bounds i)).1) ((small i).trans (t1 i))
  have hom (s : ℝ) (x : Space (m+3)) (hs : 0 < s) : z (s • x) = s*z x := by
    dsimp only [z]
    simp only [h_smul_normal _ _ hs.le]
    ring
  have pr := A.centered_path_action (b i) source (pY _) (F i).source _ _ (pX _) (pZ _)
    (F i).left (F i).right (positive_full_pair _ (crit _) _ ⟨0,A.centered⟩)
  have sumQ : ∑ l, w l = mass i := total_path_mass A (b i) Q (pY i) (F i).target
  have sumP := total_path_mass A (b i) source (pY _) (F i).source
  have integral (g : C(Sphere (m+3),ℝ)) :
      (∫ u, g u ∂(ν i).toMeasure)/n = ∑ l, g (A.normal l)*w l :=
    A.integral_pathMass (b i) Q (pY _) (F i).target g
  have low (g : V) : d₀*‖g.val‖^2 ≤ ∑ l, w l*(g.val (A.normal l))^2 := by
    rw [show (∑ l, w l*(g.val (A.normal l))^2) = _ from
      (sum_congr rfl (fun l _ => mul_comm _ _)).trans (integral (g.val^2)).symm]
    change d/n*‖g.val‖^2 ≤ _/n
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (lower g) np.le
  have los : 2*((∑ l,A.pathMass source l)-∑ l,w l) = loss i := by rw [sumQ,sumP]
  obtain ⟨r,h⟩ := A.deletion_path_trace_estimate (b i) source Q (F i).path V (c i) d₀ (cp i).le hd
    (gap i _ A (b i) (F i).coarse (bounds i)) low z B lip hom pr.1 (los ▸ tiny.le)
  change (∑ l, w l*(v i (A.normal l)-r.val (A.normal l))^2) ≤
    4*c i*(-(_ ⬝ᵥ (A.pathMatrix (b i) source *ᵥ _)))+
      (20+8*(∑ l,w l)/d₀)*(B:ℝ)^2*(2*((∑ l,A.pathMass source l)-∑ l,w l)) at h
  have tested : -((fun l => z (A.normal l).val) ⬝ᵥ (A.pathMatrix (b i) source *ᵥ (fun l => z (A.normal l).val))) =
      transportEnergy (X (j i)) (Z (j i)) (R i) source (a i) := pr.2
  rw [tested,los,sumQ] at h
  have bridge := transfer_test_error A.normal w (A.pathMass_nonneg Q) f (v i) r.val (close i)
  rw [sumQ] at bridge
  have obstruction := div_le_div_of_nonneg_right (sep r) np.le
  change η/n ≤ (∫ u, ((f-r.val)^2) u ∂(ν i).toMeasure)/n at obstruction
  rw [integral] at obstruction
  simp only [ContinuousMap.pow_apply,ContinuousMap.sub_apply,mul_comm _ (w _)] at obstruction
  dsimp only [err] at last
  linarith only [obstruction,bridge,h,energy i,last]

end AFEquality
