/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapStripFamilyFlats
import AFEquality.RulingGapHeightRatio

/-! Localizing an entire strip over its fixed rectangle to the full
sheets and local height-ratio hypotheses of the sheet obstruction. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology

theorem small_sheet_window {Ω : Set (Space 3)} (op : IsOpen Ω) (p : ℝ×ℝ)
    (atP : gridPoint p.1 p.2 ∈ Ω) {r : ℝ} (pos : 0<r) :
    ∃ b : ℝ, 0<b ∧ ball (gridPoint p.1 p.2) b ⊆ Ω ∧
      sheetProjection '' ball (gridPoint p.1 p.2) b ⊆ ball p r := by
  obtain ⟨δ,dp,within⟩ := Metric.isOpen_iff.mp op _ atP
  refine ⟨min δ r,lt_min dp pos,(ball_subset_ball (min_le_left _ _)).trans within,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have near := (mem_ball.mp hx).trans_le (min_le_right δ r)
  apply mem_ball.mpr
  rw [Prod.dist_eq]
  exact max_lt (by simpa [sheetProjection,gridPoint] using (PiLp.dist_apply_le x (gridPoint p.1 p.2) 0).trans_lt near)
    (by simpa [sheetProjection,gridPoint] using (PiLp.dist_apply_le x (gridPoint p.1 p.2) 1).trans_lt near)

/-- Equality with the entire sheet in the smaller open window.
A line point in the window has small height by the whole-strip
estimate. Conversely a graph point there has the small selected root. -/
theorem strip_restrict_to_heightSheet {N Ω : Set (Space 3)} (inc : N⊆Ω)
    {X Y I : Set ℝ} {H : ℝ} {B V : ℝ → Space 3} {η : ℝ×ℝ → ℝ}
    (coordinates : sheetProjection '' N ⊆ X ×ˢ Y)
    (small : ∀ z ∈ X ×ˢ Y, |η z| ≤ H)
    (thin : ∀ y ∈ sweptStrip Ω I B V, |height y|≤H)
    (graph : ∀ y ∈ graphWindow X Y H, y ∈ sweptStrip Ω I B V ↔ height y=η (sheetProjection y)) :
    heightSheet N η=sweptStrip N I B V := by
  ext y
  constructor
  · rintro ⟨yn,eq⟩
    have xy := coordinates (mem_image_of_mem _ yn)
    have hh : |height y|≤H := by rw [eq]; exact small _ xy
    have swept := (graph y ⟨xy.1,xy.2,hh⟩).mpr eq
    exact ⟨yn,swept.2⟩
  · rintro ⟨yn,idx⟩
    have xy := coordinates (mem_image_of_mem _ yn)
    have big : y ∈ sweptStrip Ω I B V := ⟨inc yn,idx⟩
    exact ⟨yn,(graph y ⟨xy.1,xy.2,thin y big⟩).mp big⟩

/-- A sequence of continuous graphs is defined on one neighborhood, all
graphs have one sign, every two heights there obey the *same* comparison
bound, and the sheet-flat condition holds at every sheet point. -/
structure LocalRuledSheets (N : Set (Space 3)) (F : Space 3 → ℝ) (σ : ℝ)
    (η : ℕ → (ℝ×ℝ) → ℝ) (L : ℝ) : Prop where
  comparison_positive : 0<L
  continuous : ∀ n, ContinuousOn (η n) (sheetProjection '' N)
  side : ∀ n z, z ∈ sheetProjection '' N → 0<σ*η n z
  small : TendstoUniformlyOn η (fun _ => 0) atTop (sheetProjection '' N)
  flat : ∀ n, sheetChordFlats N F (η n)
  compare : ∀ n z, z ∈ sheetProjection '' N → ∀ y ∈ sheetProjection '' N, |η n z|≤L*|η n y|

/-- Existence of a common window for the sheet obstruction, including
the height ratio, starting from the off-piece chord strips and
their graph descriptions on the rectangle. The proof selects the disc
from the normalized nonzero restrictions of the strip polynomials. -/
theorem local_sheets_from_double_chord_strips {R H σ : ℝ} {E : Set (Space 3)} {F : Space 3 → ℝ}
    (conv : ConvexOn ℝ (ball 0 R) F) {X Y : Set ℝ} (compact : IsCompact (X ×ˢ Y))
    {u v l h : ℝ} (uv : u<v) (lh : l<h) (rectangle : Ioo u v ×ˢ Ioo l h ⊆ X ×ˢ Y)
    (inside : ∀ z ∈ Ioo u v ×ˢ Ioo l h, gridPoint z.1 z.2 ∈ ball (0 : Space 3) R)
    (δ : ℕ → ℝ) (W : ℕ → Space 3) (D : ℕ → Sphere 3) (V : ℕ → ℝ → Sphere 3)
    (C : ℕ → Fin 10 → ℝ) (η : ℕ → (ℝ×ℝ) → ℝ)
    (strips : ∀ n, DoubleChordStrip R σ (δ n) E F (W n) (D n) (V n) (C n))
    (I : ℕ → Set ℝ) (sub : ∀ n, I n ⊆ Ioo (-δ n) (δ n))
    (only : ∀ n, ∀ t ∈ I n, ∀ z ∈ flatDirectionsOn (ball 0 R) F (W n+t • (D n).val), ∃ a : ℝ, z=a • (V n t).val)
    (cont : ∀ n, ContinuousOn (η n) (X ×ˢ Y)) (small : TendstoUniformlyOn η (fun _ => 0) atTop (X ×ˢ Y))
    (bound : ∀ n z, z ∈ X ×ˢ Y → |η n z|≤H)
    (thin : ∀ n y, y ∈ sweptStrip (ball 0 R) (I n) (fun t => W n+t • (D n).val) (fun t => (V n t).val) → |height y|≤H)
    (graph : ∀ n, ∀ y ∈ graphWindow X Y H, y ∈ sweptStrip (ball 0 R) (I n)
      (fun t => W n+t • (D n).val) (fun t => (V n t).val) ↔ height y=η n (sheetProjection y)) :
    ∃ (k : ℕ → ℕ) (p : ℝ×ℝ) (b L : ℝ), StrictMono k ∧ p ∈ Ioo u v ×ˢ Ioo l h ∧ 0<b ∧
      ball (gridPoint p.1 p.2) b ⊆ ball (0 : Space 3) R ∧
      LocalRuledSheets (ball (gridPoint p.1 p.2) b) F σ (η ∘ k) L := by
  let lift (n : ℕ) (z : ℝ×ℝ) := xyz z.1 z.2 (z.1*z.2+η n z)
  have proj (n z) : sheetProjection (lift n z)=z := by ext <;> simp [lift,sheetProjection]
  have ht (n z) : height (lift n z)=η n z := by simp [lift,height]
  have members (n z) (zk : z ∈ X ×ˢ Y) := (graph n (lift n z)
    ⟨by simpa [lift] using zk.1,by simpa [lift] using zk.2,by rw [ht]; exact bound _ _ zk⟩).mpr (by rw [ht,proj])
  have signs (n z) (zk : z ∈ X ×ˢ Y) : 0<σ*η n z := by
    obtain ⟨yn,t,ti,s,eq⟩ := members n z zk
    have a := (strips n).side t (sub n ti) s (eq ▸ yn)
    rwa [← eq,ht] at a
  have roots (n z) (zk : z ∈ X ×ˢ Y) : affineQuadratic (C n) (lift n z)=0 := by
    obtain ⟨_,t,ti,s,eq⟩ := members n z zk
    rw [eq]
    exact (strips n).polynomial _ (sub n ti) _
  obtain ⟨k,p,r,L,mk,rp,lp,disc,ratio⟩ := strip_height_ratio_for_quadrics compact uv lh rectangle C
    (fun n => (strips n).polynomial_ne) η small (fun n z zk => fun zero => by simpa [zero] using signs n z zk) roots
  have pRect := disc (mem_ball_self rp)
  obtain ⟨b,bp,inc,coordinates⟩ := small_sheet_window isOpen_ball p (inside p pRect) rp
  let N := ball (gridPoint p.1 p.2) b
  have within : sheetProjection '' N ⊆ X ×ˢ Y := coordinates.trans (disc.trans rectangle)
  obtain ⟨n₀,good⟩ := eventually_atTop.mp ratio
  let m := fun n => k (n₀+n)
  have mm : StrictMono m := fun _ _ lt => mk (Nat.add_lt_add_left lt n₀)
  refine ⟨m,p,b,L,mm,pRect,bp,inc,lp,fun n => (cont _).mono within,fun n z hz => signs _ z (within hz),?_,?_,?_⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε positive
    filter_upwards [mm.tendsto_atTop (Metric.tendstoUniformlyOn_iff.mp small ε positive)] with n good
    exact fun z hz => good z (within hz)
  · intro n
    apply (strips (m n)).sheet_chord_flats_on conv inc (sub _) (only _) (η (m n))
    exact strip_restrict_to_heightSheet inc within (bound _) (thin _) (graph _)
  · intro n x hx y hy
    exact good (n₀+n) (Nat.le_add_right _ _) x (within hx) y (coordinates hy)

end AFEquality.Parabolic
