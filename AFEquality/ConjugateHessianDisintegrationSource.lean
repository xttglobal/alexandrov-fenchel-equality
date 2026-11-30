/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ConjugateHessianDisintegrationTransport

/-! Selecting the primal and dual windows from an original chord patch. -/

noncomputable section
namespace AFEquality.ConjugateHessianDisintegration
open Set Metric Filter MeasureTheory NullExtremeInterior Extrusion Extrusion.WallLeaf
open scoped Topology RealInnerProductSpace

private theorem mix_height {v z : Space 2} {l r : ℝ} (sum : l+r=1) (s : ℝ) :
    atHeight (l • v+r • z) s = l • atHeight v s+r • atHeight z s := by
  rw [← atHeight_smul,← atHeight_smul,← atHeight_add,← add_mul,sum,one_mul]

def sliceWindow {Ω : Set (Space 3)} (op : IsOpen Ω) (cv : Convex ℝ Ω) {K : Set (Space 2)}
    (comp : IsCompact K) (ne : K.Nonempty) (s : ℝ) (inK : ∀ y ∈ K, atHeight y s ∈ Ω) :
    MixedChartWindow 2 where
  domain := (fun y => atHeight y s) ⁻¹' Ω
  isOpen := op.preimage (continuous_atHeight.comp (continuous_id.prodMk continuous_const))
  convex := by
    intro x hx y hy l r hl hr sum
    change atHeight (l • x+r • y) s ∈ Ω
    rw [mix_height sum s]
    exact cv hx hy hl hr sum
  region := K
  compact := comp
  nonempty := ne
  subset := inK

def sliceEntry {Ω : Set (Space 3)} {f : Space 3 → ℝ} (op : IsOpen Ω) (cv : ConvexOn ℝ Ω f)
    {K : Set (Space 2)} (comp : IsCompact K) (ne : K.Nonempty) (s : ℝ)
    (inK : ∀ y ∈ K, atHeight y s ∈ Ω) : (sliceWindow op cv.1 comp ne s inK).Entry :=
  ⟨fun y => f (atHeight y s),⟨(sliceWindow op cv.1 comp ne s inK).convex,
    by
      intro x hx y hy l r hl hr sum
      change f (atHeight (l • x+r • y) s) ≤ _
      rw [mix_height sum s]
      exact cv.2 hx hy hl hr sum⟩⟩

/-- Data selected before extracting any Hessian measure. The compact disk K,
primal chord sections and common dual window are all supplied by the patch. -/
structure Source {Ω : Set (Space 3)} {f : Space 3 → ℝ} (P : ChordPatch Ω f) where
  radius : ℝ
  pos : 0<radius
  K : Set (Space 2)
  F : ℝ → Slice K
  W : MixedChartWindow 2
  V : ℝ → MixedChartWindow 2
  primal : ∀ s, (V s).Entry
  slice_eq : ∀ s ∈ Icc (-radius) radius, (F s).f=fun y => f (atHeight y s)
  primal_eq : ∀ s ∈ Icc (-radius) radius, (primal s).val=(F s).f
  base : ball 0 radius ⊆ interior K
  interior_primal : ∀ s ∈ Icc (-radius) radius, interior (V s).region=interior K
  dual : (F 0).point ⁻¹' ball 0 radius ⊆ interior W.region
  bound : ∃ C : ℝ, ∀ y ∈ ball 0 radius, ‖P.w y‖ ≤ C
  fit : ∀ y ∈ ball 0 radius, ∀ s ∈ Icc (-radius) radius, chartPoint P.w y s ∈ P.O
  transport : ∀ s ∈ Icc (-radius) radius, ∀ y ∈ ball 0 radius,
    y+s • P.w y ∈ interior K ∧ subgradOn K (F 0).f y=subgradOn K (F s).f (y+s • P.w y)

theorem exists_source {Ω : Set (Space 3)} {f : Space 3 → ℝ} (P : ChordPatch Ω f)
    (op : IsOpen Ω) (cv : ConvexOn ℝ Ω f) : Nonempty (Source P) := by
  classical
  obtain ⟨b,c,bpos,bc,fit,move⟩ := P.exists_box_radii
  let K := closedBall (0 : Space 2) c
  let a := b/2
  let I := Ioo (-b) b
  have cp : 0<c := bpos.trans bc
  have ap : 0<a := half_pos bpos
  have ab : a<b := half_lt_self bpos
  have hi : Icc (-a) a ⊆ I := fun s hs => ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have z : (0:ℝ) ∈ I := ⟨by linarith,bpos⟩
  have ne : K.Nonempty := ⟨0,mem_closedBall_self cp.le⟩
  have cK : IsCompact K := isCompact_closedBall .. 
  have ik : interior K=ball 0 c := interior_closedBall _ cp.ne'
  let time (s : ℝ) := if s∈I then s else 0
  have ht (s : ℝ) : time s ∈ I := by by_cases hs : s ∈ I <;> simp [time,hs,z]
  have hfit (s : ℝ) (y : Space 2) (hy : y ∈ K) := fit y hy (time s) (Ioo_subset_Icc_self (ht s))
  let F (s : ℝ) := physicalSlice P op cv (convex_closedBall 0 c) cK ne (time s) (fun y hy => hfit s y hy)
  let V (s : ℝ) := sliceWindow op cv.1 cK ne (time s) (fun y hy => P.inside (hfit s y hy))
  let p (s : ℝ) := sliceEntry op cv cK ne (time s) (fun y hy => P.inside (hfit s y hy))
  have iss : closedBall (0 : Space 2) a ⊆ interior K := by rw [ik]; exact closedBall_subset_ball (ab.trans bc)
  obtain ⟨W,du⟩ := exists_dual_window (F 0) (isCompact_closedBall 0 a) ball_subset_closedBall iss
  have eq (s : ℝ) (hs : s ∈ I) : (F s).f=fun y => f (atHeight y s) := by
    change (fun y => f (atHeight y (time s)))=_
    rw [show time s=s by simp [time,hs]]
  have into (y : Space 2) (hy : y ∈ ball 0 a) (s : ℝ) (hs : s ∈ I) :
      y+s • P.w y ∈ ball 0 c := move y ((ball_subset_closedBall.trans (closedBall_subset_closedBall ab.le)) hy)
        s (Ioo_subset_Icc_self hs)
  have cw : ContinuousOn P.w (closedBall 0 a) := P.continuous_w (fun y hy =>
    fit y (interior_subset (iss hy)) 0 ⟨by linarith,bpos.le⟩)
  obtain ⟨C,hC⟩ := (isCompact_closedBall 0 a).exists_bound_of_continuousOn cw
  refine ⟨⟨a,ap,K,F,W,V,p,(fun s hs => eq s (hi hs)),(fun _ _ => rfl),
    ball_subset_closedBall.trans iss,(fun _ _ => rfl),du,⟨C,fun y hy => hC y (ball_subset_closedBall hy)⟩,?_,?_⟩⟩
  · intro y hy s hs
    exact fit _ (ball_subset_closedBall (into _ hy _ (hi hs))) _ (Ioo_subset_Icc_self (hi hs))
  · intro s hs y hy
    refine ⟨ik ▸ into y hy s (hi hs),?_⟩
    rw [eq 0 z,eq s (hi hs)]
    simpa only [zero_smul,add_zero] using P.slice_subgrad op cv K (convex_closedBall 0 c)
      isOpen_Ioo z (y:=y) (fun z hz s hs => fit z hz s (Ioo_subset_Icc_self hs))
      (fun t ht => ball_subset_closedBall (into y hy t ht)) z (hi hs)

end AFEquality.ConjugateHessianDisintegration
