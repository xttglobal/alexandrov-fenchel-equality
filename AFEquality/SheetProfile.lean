/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SheetFrame
import AFEquality.SheetRulingLimits
import AFEquality.SheetTraceBend

/-! Extraction of the normalized double profile on one fixed cylinder. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Extrusion
open scoped Topology

structure SheetProfile (N : Set (Space 3)) (g : Space 3 → ℝ) (δ : ℕ → ℝ) (L M a : ℝ) where
  k : ℕ → ℕ
  mono : StrictMono k
  center : ℕ → ℝ
  slope : ℕ → RuledSlope
  mass : ℕ → ℝ
  mass_pos : ∀ n, 0<mass n
  centerLimit : ℝ
  center_mem : centerLimit∈Icc (-2*a) (2*a)
  center_tendsto : Tendsto center atTop (𝓝 centerLimit)
  body : Body 4
  convergence : TendstoUniformlyOn (fun n => sheetNormalized g (center n) (δ (k n)) (slope n) (mass n))
    (chartFunction 0 body) atTop (sheetBlock (L/8) (4*M))
  unit_bend : chartFunction 0 body (gridPoint 0 1)+chartFunction 0 body (gridPoint 0 (-1))-
    2*chartFunction 0 body (gridPoint 0 0)=1
  into : ∀ n, MapsTo (sheetDilation (center n) (δ (k n))) (sheetOpenBlock (L/8) (4*M)) N
  row : ∀ n x, x∈sheetOpenBlock (L/8) (4*M) → (sheetDilation (center n) (δ (k n)) x) 1∈Icc (-4*a) (4*a)

theorem exists_sheetProfile {Ω N : Set (Space 3)} (op : IsOpen Ω) (on : IsOpen N) (inc : N⊆Ω)
    {g : Space 3 → ℝ} (cv : ConvexOn ℝ Ω g) (aff : affineOnDoubleRulings N g) (flat : doubleRulingFlats N g)
    {L M a : ℝ} (lp : 0<L) (mp : 1<M) (ap : 0<a)
    (patch : ∀ s∈Icc (-L) L, ∀ t∈Icc (-4*a) (4*a), gridPoint s t∈N)
    (δ : ℕ → ℝ) (dp : ∀ n, 0<δ n) (dt : Tendsto δ atTop (𝓝 0)) :
    Nonempty (SheetProfile N g δ L M a) := by
  let R := 1+max (20*M) (20*M/L)
  have r₁ : 20*M≤R := by dsimp [R]; linarith [le_max_left (20*M) (20*M/L)]
  have r₂ : 20*M≤L*R := by
    have le : 20*M/L ≤ R := by dsimp [R]; linarith [le_max_right (20*M) (20*M/L)]
    simpa [mul_comm R] using (div_le_iff₀ lp).mp le
  have rp : 1≤R := by linarith
  let T := max R (L*R)+5*M
  have tr : R≤T := by dsimp [T]; linarith [le_max_left R (L*R)]
  have tlr : L*R≤T := by dsimp [T]; linarith [le_max_right R (L*R)]
  have tm : 5*M≤T := by dsimp [T]; linarith [le_max_left R (L*R)]
  obtain ⟨ε,ep,fits⟩ := sheetDilation_uniform_in_patch (T:=T) (a:=a) on (fun s hs t ht => patch _ hs _ ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  have small : ∀ᶠ n in atTop, |δ n|<ε ∧ R*δ n<a := by
    exact (dt.abs.eventually_lt_const (by simpa using ep)).and ((dt.const_mul R).eventually_lt_const (by simpa using ap))
  obtain ⟨n₀,tail⟩ := eventually_atTop.mp small
  let j (n : ℕ) := n₀+n
  have J : StrictMono j := fun _ _ h => Nat.add_lt_add_left h _
  have sm (n : ℕ) := tail (j n) (Nat.le_add_right ..)
  have base : (0:ℝ)∈Icc (-L) L := ⟨by linarith,lp.le⟩
  obtain ⟨C,cp,selected⟩ := exists_controlled_grid_bend op cv flat ap (patch 0 base 0 ⟨by linarith,by linarith⟩)
    (fun t ht => inc (patch _ base t ht)) rp
  choose c cm bm bounded using fun n => selected (δ (j n)) (dp _) (sm n).2
  let m (n : ℕ) := lineBend (fun t => g (gridPoint 0 t)) (δ (j n)) (c n)
  have cen (n) := inc (patch _ base (c n) ⟨by linarith [(cm n).1],by linarith [(cm n).2]⟩)
  choose p hp using fun n => subgradOn_nonempty op cv (cen n)
  let F (n : ℕ) := sheetNormalized g (c n) (δ (j n)) (p n) (m n)
  have into (n) := fits _ (sm n).1 _ (cm n)
  let O := sheetOpenBlock (L/6) (5*M)
  let K := sheetBlock (L/8) (4*M)
  have covers : O⊆sheetBlock L T := fun x hx => ⟨by linarith [hx.1],hx.2.1.le.trans tm,hx.2.2.le.trans tm⟩
  have sub : K⊆O := sheetBlock_subset_open (by linarith) (by linarith)
  have oc : ∀ n, ConvexOn ℝ O (F n) := fun n => sheetNormalized_convex (sheetOpenBlock_convex ..) cv _ _
    (dp _).ne' (p n) (bm n) (fun x hx => inc (into n (covers hx)))
  have bound (n x) (hx : x∈O) : |F n x|≤2*C := by
    have ends (s) (hs : s∈({-L,L,0}:Set ℝ)) (t) (ht : t∈({c n-δ (j n)*R,c n+δ (j n)*R}:Set ℝ)) : gridPoint s t∈N := by
      apply patch
      · simp only [mem_insert_iff,mem_singleton_iff] at hs
        rcases hs with rfl|rfl|rfl <;> constructor <;> linarith
      · have small := (sm n).2
        have pp := mul_pos (dp (j n)) (show 0<R by linarith)
        simp only [mem_insert_iff,mem_singleton_iff] at ht
        rcases ht with rfl|rfl <;> constructor <;> nlinarith [(cm n).1,(cm n).2]
    have corners (s) (hs : s∈({-L,L}:Set ℝ)) (t) (ht : t∈({-R,R}:Set ℝ)) : gridPoint s t∈sheetBlock L T := by
      have es : |s|=L := by
        simp only [mem_insert_iff,mem_singleton_iff] at hs
        rcases hs with rfl|rfl <;> simp [abs_of_pos lp]
      have et : |t|=R := by
        simp only [mem_insert_iff,mem_singleton_iff] at ht
        rcases ht with rfl|rfl <;> simp [abs_of_pos (show 0<R by linarith)]
      change |gridPoint s t 0|≤L ∧ |gridPoint s t 1|≤T ∧ |gridPoint s t 2|≤T
      simpa only [gridPoint,xyz_first,xyz_second,xyz_third,abs_mul,es,et] using And.intro (le_refl L) (And.intro tr tlr)
    have hb := sheetNormalized_control inc (sheetBlock_convex L T) cv aff (dp _).ne' lp (by linarith : 0<R) (bm n) (hp n)
      (fun x hx => inc (into n hx)) ends corners (by simpa only [mul_comm (δ (j n)) R] using bounded n)
      (show |x 0|≤L/4 by linarith [hx.1]) (show |x 1|≤R/4 by linarith [hx.2.1]) (show |x 2|≤L*R/4 by linarith [hx.2.2])
    rw [abs_of_nonneg hb.2.1]
    exact hb.2.2
  obtain ⟨v,vm,q,qm,qt⟩ := isCompact_Icc.tendsto_subseq cm
  obtain ⟨ρ,pp,tube⟩ := (sheetBlock_compact (L/8) (4*M)).exists_cthickening_subset_open (sheetOpenBlock_open ..) sub
  obtain ⟨B,k,km,gt⟩ := exists_uniform_chart_subsequence 0 (sheetOpenBlock_open ..) (sheetBlock_compact (L/8) (4*M))
    ⟨0,zero_sheetBlock (by positivity) (by linarith)⟩ pp (show 0≤2*C by positivity) tube (F ∘ q)
    (fun n => oc _) (fun n x hx => bound _ x (tube hx))
  let u := q ∘ k
  have uk := qm.comp km
  have pts (t) (ht : t∈({-1,0,1}:Set ℝ)) : gridPoint 0 t∈K := by
    change |gridPoint 0 t 0|≤_ ∧ |gridPoint 0 t 1|≤_ ∧ |gridPoint 0 t 2|≤_
    simp only [mem_insert_iff,mem_singleton_iff] at ht
    rcases ht with rfl|rfl|rfl <;> simp only [gridPoint,xyz_first,xyz_second,xyz_third,zero_mul,abs_zero,abs_neg,abs_one] <;> exact ⟨by linarith,by linarith,by linarith⟩
  refine ⟨⟨j ∘ u,J.comp uk,c ∘ u,p ∘ u,m ∘ u,(fun n => bm _),v,vm,qt.comp km.tendsto_atTop,B,gt,
    unit_bend_in_limit _ _ gt pts (fun n => sheetNormalized_unit_bend _ _ _ (bm _).ne' rfl),?_,?_⟩⟩
  · intro n x hx
    apply into (u n)
    exact covers (sub (sheetOpenBlock_subset hx))
  · intro n x hx
    have sm' := (sm (u n)).2
    have cm' := cm (u n)
    have b : |δ (j (u n))*x 1|≤R*δ (j (u n)) := by
      rw [abs_mul,abs_of_pos (dp _),mul_comm R]
      exact mul_le_mul_of_nonneg_left (by linarith [hx.2.1]) (dp _).le
    simp only [sheetDilation,xyz_second,Function.comp_apply]
    exact ⟨by linarith [(abs_le.mp b).1,cm'.1],by linarith [(abs_le.mp b).2,cm'.2]⟩

end AFEquality.Parabolic

