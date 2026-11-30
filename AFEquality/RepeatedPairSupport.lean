/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SupportSlotTools

/-! The lower support inclusion for one distinct body and arbitrarily many
copies of another. A single envelope replaces all copies on the same cap. -/

noncomputable section
namespace AFEquality
open Set Metric MeasureTheory Extrusion

private theorem cons_same {m : ℕ} {α : Type*} (a : α) :
    Fin.cons a (fun _ : Fin m => a) = fun _ => a :=
  funext fun j => Fin.cases rfl (fun _ => rfl) j

private theorem map_two_values {m : ℕ} {α β : Type*} (f : α → β) (a b : α) :
    f ∘ Fin.cons a (fun _ : Fin m => b) = Fin.cons (f a) (fun _ => f b) :=
  funext fun j => Fin.cases rfl (fun _ => rfl) j

private theorem repeated_center {m : ℕ} (i : Fin (m+3)) (K L : Body (m+3))
    (he : 0 ∈ functionExtremePoints
      (fun j => chartFunction i ((Fin.cons L (fun _ : Fin (m+1) => K) : Fin (m+2) → Body (m+3)) j)))
    (ballSupport : SchneiderFor (Fin.cons (ballBody _) (Fin.cons L (fun _ : Fin m => K)))) :
    gnomonic i 0 ∈ (mixedAreaMeasure (Fin.cons L (fun _ : Fin (m+1) => K)) : Measure _).support := by
  classical
  let A : Fin (m+2) → Body (m+3) := Fin.cons L (fun _ : Fin (m+1) => K)
  let C : Fin (m+1) → Body (m+3) := Fin.cons L (fun _ : Fin m => K)
  let u := gnomonic i 0
  have eA : u ∈ extremeDirections A := (gnomonic_extreme_iff i A 0).mpr he
  have cut : A ∘ (Fin.castSuccEmb : Fin (m+1) ↪ Fin (m+2)) = C := by
    funext j
    refine Fin.cases rfl (fun k => ?_) j
    change (Fin.cons L (fun _ : Fin (m+1) => K) : Fin (m+2) → Body (m+3)) k.succ.castSucc = K
    rw [← Fin.succ_castSucc,Fin.cons_succ]
  have tailDir : u ∈ extremeDirections C := cut ▸ (extreme_is_subtuple A _ eA)
  have hBall := mem_ball_support_of_tail C u tailDir ballSupport
  have swap : (mixedAreaMeasure (Fin.cons K C)).toMeasure = (mixedAreaMeasure A).toMeasure := by
    rw [area_cons_swap]
    simp only [cons_same,A]
  by_contra out
  let μ := (mixedAreaMeasure A).toMeasure
  have op : IsOpen (gnomonic i ⁻¹' μ.supportᶜ) := Measure.isClosed_support.isOpen_compl.preimage (continuous_gnomonic i)
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp op 0 out
  have old : μ (gnomonic i '' ball 0 r)=0 := measure_mono_null (image_subset_iff.mpr sub) Measure.measure_compl_support
  obtain ⟨P,flats,_,diag,replace⟩ := envelope_body_replacement_family i K (ballBody _) C hr (swap.symm ▸ old) hBall
  let J := (Finset.univ : Finset (Fin (m+2))).erase 0
  have changed : J.piecewise (fun _ => P) A = Fin.cons L (fun _ : Fin (m+1) => P) := by
    funext j
    exact Fin.cases (by simp [J,A]) (fun k => by simp [J,Fin.succ_ne_zero]) j
  have slots (j : Fin (m+2)) : j ∈ J → A j=K :=
    Fin.cases (by simp [J]) (fun _ _ => rfl) j
  have mixed := replace A J slots old
  rw [changed] at mixed
  have repDir : u ∈ extremeDirections (fun _ : Fin (m+1) => K) :=
    extreme_is_subtuple A (Fin.succEmb _) eA
  have atP : u ∈ extremeDirections (fun _ : Fin (m+1) => P) := by
    apply (gnomonic_extreme_iff i _ 0).mpr
    apply functionExtremePoints_of_fewer_flats (fun _ : Fin (m+1) => chartFunction i K) _
      (fun _ => convexOn_chartFunction i K) (fun _ => convexOn_chartFunction i P) (fun _ => flats)
    exact (gnomonic_extreme_iff i _ 0).mp repDir
  have sumFlat (d : Space (m+2)) (hd : d ∈ symmetricFlatDirections (chartFunction i (P+L)) 0) : d=0 := by
    obtain ⟨p,l⟩ := (flat_add_chart i P L 0 d).mp hd
    apply no_common_flat_at_extreme (fun j => chartFunction i (A j)) (fun _ => convexOn_chartFunction i _) he
    exact Fin.cases l (fun _ => flats p)
  have ballP := mem_ball_support_of_tail (fun _ : Fin (m+1) => P) u atP (schneiderFor_ball_repeated P)
  have supp := no_chart_flat_lifts_support i (P+L) (ballBody _) (fun _ : Fin (m+1) => P) sumFlat ballP
  let D := ball (0 : Space (m+2)) (r/2)
  have positive := (Measure.mem_support_iff_forall _).mp supp (gnomonic i '' D)
    (((isOpenMap_gnomonic i) D isOpen_ball).mem_nhds (mem_image_of_mem _ (mem_ball_self (half_pos hr))))
  apply positive.ne'
  change (mixedAreaMeasure (Fin.cons (P+L) (fun _ : Fin (m+1) => P))).toMeasure _ = 0
  rw [area_cons_add,Measure.add_apply,cons_same,diag,mixed,add_zero]

/-- The support identity for a body repeated in all but one slot, for arbitrary
nonempty compact convex bodies in every ambient dimension at least two. -/
theorem schneiderFor_one_distinct (m : ℕ) (K L : Body (m+2)) :
    SchneiderFor (Fin.cons L (fun _ : Fin m => K)) := by
  induction m with
  | zero =>
    have e : Fin.cons L (fun _ : Fin 0 => K) = fun _ => L :=
      funext fun j => Fin.cases rfl (fun k => k.elim0) j
    rw [e]
    exact schneiderFor_repeated L
  | succ m ih =>
    apply schneider_of_center_support
    intro R i
    dsimp only
    rw [map_two_values]
    intro he
    apply repeated_center i _ _ he
    apply schneiderFor_cons_ball_of_projections
    intro U
    change SchneiderFor ((fun A => project 0 (Orthogonal.body U A)) ∘ Fin.cons (Orthogonal.body R L)
      (fun _ : Fin m => Orthogonal.body R K))
    rw [map_two_values]
    exact ih _ _

end AFEquality
