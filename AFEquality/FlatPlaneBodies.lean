/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FlatPlaneSplit
import AFEquality.TranslatedBoundaryHull

/-! A one-sided convex splitting of a chart reference preserves nullity.
Its comparison support is unchanged on one open side and misses the
other open side. -/

noncomputable section
namespace AFEquality.Extrusion
open Set Metric MeasureTheory

theorem chart_area_null_congr {m : ℕ} (i : Fin (m+2)) (C L : Fin (m+1) → Body (m+2))
    {O D : Set (Space (m+1))} (ho : IsOpen O) (hd : IsOpen D) (inc : D ⊆ O)
    (agree : ∀ j, EqOn (chartFunction i (C j)) (chartFunction i (L j)) O) :
    (mixedAreaMeasure C).toMeasure (gnomonic i '' D)=0 ↔
      (mixedAreaMeasure L).toMeasure (gnomonic i '' D)=0 := by
  rw [← mixed_chart_null_iff i C hd,← mixed_chart_null_iff i L hd]
  rw [mixedMass_eq_of_agree_near isOpen_univ isOpen_univ ho (subset_univ _) (subset_univ _) inc
    _ _ (fun j => convexOn_chartFunction i (C j)) (fun j => convexOn_chartFunction i (L j))
    convex_univ convex_univ agree]

theorem chart_area_support_congr {m : ℕ} (i : Fin (m+2)) (C L : Fin (m+1) → Body (m+2))
    {O : Set (Space (m+1))} (ho : IsOpen O) {x : Space (m+1)} (hx : x ∈ O)
    (agree : ∀ j, EqOn (chartFunction i (C j)) (chartFunction i (L j)) O) :
    gnomonic i x ∈ (mixedAreaMeasure C).toMeasure.support ↔
      gnomonic i x ∈ (mixedAreaMeasure L).toMeasure.support := by
  have go (B T : Fin (m+1) → Body (m+2))
      (eq : ∀ j, EqOn (chartFunction i (B j)) (chartFunction i (T j)) O)
      (mem : gnomonic i x ∈ (mixedAreaMeasure B).toMeasure.support) :
      gnomonic i x ∈ (mixedAreaMeasure T).toMeasure.support := by
    by_contra out
    let D := O ∩ gnomonic i ⁻¹' (mixedAreaMeasure T).toMeasure.supportᶜ
    have dOpen : IsOpen D := ho.inter (Measure.isClosed_support.isOpen_compl.preimage (continuous_gnomonic i))
    have z : (mixedAreaMeasure T).toMeasure (gnomonic i '' D)=0 :=
      measure_mono_null (image_subset_iff.mpr inter_subset_right) Measure.measure_compl_support
    have before := (chart_area_null_congr i B T ho dOpen inter_subset_left eq).mpr z
    exact ((Measure.mem_support_iff_forall _).mp mem _
      (((isOpenMap_gnomonic i) D dOpen).mem_nhds (mem_image_of_mem _ (show x ∈ D from ⟨hx,out⟩)))).ne' before
  exact ⟨go C L agree,go L C (fun j => (agree j).symm)⟩

/-- Splitting just one of the two partners along a supporting affine
patch suffices. All three bodies may have empty interior. -/
theorem one_sided_partner_body (i : Fin 4) (K L J : Body 4) (a : Space 3) {R : ℝ} (hR : 0<R)
    {Ω : Set (Space 3)} (ho : IsOpen Ω) (cv : Convex ℝ Ω) (inside : closedBall a R ⊆ Ω)
    (n p : Space 3 →L[ℝ] ℝ) (b c : ℝ)
    (minor : ∀ x ∈ Ω, p x+c ≤ chartFunction i L x)
    (flat : ∀ x ∈ Ω, n x=b → chartFunction i L x=p x+c)
    (nullity : (mixedAreaMeasure (![K,L,J] : Fin 3 → Body 4)).toMeasure (gnomonic i '' ball a R)=0) :
    ∃ P : Body 4,
      (mixedAreaMeasure (![K,P,J] : Fin 3 → Body 4)).toMeasure (gnomonic i '' ball a R)=0 ∧
      ∀ y ∈ ball a R,
        (b < n y → (gnomonic i y ∈ (mixedAreaMeasure (![ballBody _,P,J] : Fin 3 → Body 4)).toMeasure.support ↔
          gnomonic i y ∈ (mixedAreaMeasure (![ballBody _,L,J] : Fin 3 → Body 4)).toMeasure.support)) ∧
        (n y < b → gnomonic i y ∉ (mixedAreaMeasure (![ballBody _,P,J] : Fin 3 → Body 4)).toMeasure.support) := by
  obtain ⟨F,G,fc,gc,sum,pos,neg⟩ := split_at_flat_plane ho ((convexOn_chartFunction i L).subset (subset_univ Ω) cv)
    n p b c minor flat
  have ne : (closedBall a R).Nonempty := ⟨a,mem_closedBall_self hR.le⟩
  obtain ⟨P,_,rep⟩ := exists_body_chart_eqOn i ho (isCompact_closedBall a R) inside fc ne
  obtain ⟨Q,_,rep'⟩ := exists_body_chart_eqOn i ho (isCompact_closedBall a R) inside gc ne
  let D := ball a R
  have sub : D ⊆ Ω := ball_subset_closedBall.trans inside
  have tuple (j : Fin 3) : EqOn (chartFunction i ((![P+Q,K,J] : Fin 3 → Body 4) j))
      (chartFunction i ((![L,K,J] : Fin 3 → Body 4) j)) D := by
    fin_cases j
    · intro x hx
      change h (P+Q) (chartVector i x)=chartFunction i L x
      rw [h_add]
      exact ((congrArg₂ (·+·) (rep (ball_subset_closedBall hx)) (rep' (ball_subset_closedBall hx))).trans (sum x (sub hx)))
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  have swap (U : Body 4) : (mixedAreaMeasure (![K,U,J] : Fin 3 → Body 4)).toMeasure =
      (mixedAreaMeasure (![U,K,J] : Fin 3 → Body 4)).toMeasure := area_cons_swap (![J] : Fin 1 → Body 4) K U
  rw [swap L] at nullity
  have z := (chart_area_null_congr i _ _ isOpen_ball isOpen_ball (Subset.rfl : D ⊆ D) tuple).mpr nullity
  change (mixedAreaMeasure (Fin.cons (P+Q) (![K,J] : Fin 2 → Body 4))).toMeasure _=0 at z
  rw [area_cons_add,Measure.add_apply,add_eq_zero] at z
  refine ⟨P,(swap P).symm ▸ z.1,?_⟩
  intro y hy
  obtain ⟨v,ev⟩ := exists_chart_affine_point i p c
  constructor
  · intro side
    have op : IsOpen (D ∩ {x | b < n x}) := isOpen_ball.inter (isOpen_lt continuous_const n.continuous)
    apply chart_area_support_congr i _ _ op (show y ∈ D ∩ {x | b < n x} from ⟨hy,side⟩)
    intro j
    fin_cases j
    · exact fun _ _ => rfl
    · intro x hx; exact (rep (ball_subset_closedBall hx.1)).trans (pos x (sub hx.1) hx.2)
    · exact fun _ _ => rfl
  · intro side mem
    let T : Fin 3 → Body 4 := ![ballBody _,pointBody v,J]
    have absent : (mixedAreaMeasure T).toMeasure=0 := (mixedAreaMeasure_represents T).unique (mixedAreaMeasure_zero_of_point 1 v rfl)
    have eq (j : Fin 3) : EqOn (chartFunction i ((![ballBody _,P,J] : Fin 3 → Body 4) j)) (chartFunction i (T j)) (D ∩ {x | n x < b}) := by
      fin_cases j
      · exact fun _ _ => rfl
      · intro x hx
        change chartFunction i P x=h (pointBody v) (chartVector i x)
        rw [h_point,ev]
        exact (rep (ball_subset_closedBall hx.1)).trans (neg x (sub hx.1) hx.2)
      · exact fun _ _ => rfl
    have impossible := (chart_area_support_congr i _ T (isOpen_ball.inter (isOpen_lt n.continuous continuous_const))
      (show y ∈ D ∩ {x | n x < b} from ⟨hy,side⟩) eq).mp mem
    simpa [absent] using impossible

end AFEquality.Extrusion
