/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapStripFamilyEndpoint

/-! The pointwise and compact off-quadric exclusion, from the uniform-radius
incidence squares and the positive-sheet contradiction. All intermediate
chord, quadric, graph and sheet-flat claims are derived. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter RuledQuadric
open scoped Topology

/-- The pre-normalization incidence information before selecting an
interior cross-line. Its open range of first parameters may be arbitrarily
short, while each transverse stroke has the common length 2δ. -/
structure OffPieceIncidenceSquare (R δ : ℝ) (E : Set (Space 3)) (U F : Space 3 → ℝ) (y : Space 3) where
  e : Sphere 3
  D : ℝ → Sphere 3
  V : ℝ → ℝ → Sphere 3
  J : Set ℝ
  equation : Transformation
  interval : (interior J).Nonempty
  bounded : J⊆Icc (-δ) δ
  base : lineAffinity R F y e
  anchors : ∀ s ∈ interior J, y+s • e.val ∈ ball (0 : Space 3) R
  stem : ∀ s ∈ interior J, lineAffinity R U (y+s • e.val) (D s)
  stem_quadric : ∀ s ∈ interior J, ∀ t : ℝ, splitForm (equation ((y+s • e.val)+t • (D s).val,1))=0
  extreme : ∀ s ∈ interior J, ∀ t ∈ Ioo (-δ) δ, (y+s • e.val)+t • (D s).val ∈ E ∩ ball 0 R
  continuous : ∀ s ∈ interior J, ContinuousOn (V s) (Ioo (-δ) δ)
  transverse : ∀ s ∈ interior J, ∀ t ∈ Ioo (-δ) δ, (V s t).val ∉ ℝ ∙ (D s).val
  double_affine : ∀ s ∈ interior J, ∀ t ∈ Ioo (-δ) δ, lineAffinity R F ((y+s • e.val)+t • (D s).val) (V s t)
  double_quadric : ∀ s ∈ interior J, ∀ t ∈ Ioo (-δ) δ, ∀ h : ℝ,
    splitForm (equation (((y+s • e.val)+t • (D s).val)+h • (V s t).val,1))=0
  double_flat : ∀ s ∈ interior J, ∀ t ∈ Ioo (-δ) δ, ∀ z ∈ flatDirectionsOn (ball 0 R) F ((y+s • e.val)+t • (D s).val),
    ∃ a : ℝ, z=a • (V s t).val

/-- The incidence square and the one-sided limiting sequence generate
a family of signed ruled sheets through one smaller common ball. -/
theorem sheets_of_incidence_squares {R σ δ : ℝ} {E : Set (Space 3)} {U F : Space 3 → ℝ}
    (dp : 0<δ) (cu : ConvexOn ℝ (ball 0 R) U) (cf : ConvexOn ℝ (ball 0 R) F)
    (flatU : ∀ y ∈ ball (0 : Space 3) R, height y=0 → ∀ v ∈ flatDirectionsOn (ball 0 R) U y, graphRulingDirection 0 y v)
    (flatF : ∀ y ∈ ball (0 : Space 3) R, height y=0 → ∀ v ∈ flatDirectionsOn (ball 0 R) F y, graphRulingDirection 1 y v)
    {b : Space 3} (inside : b ∈ ball (0 : Space 3) R) (piece : height b=0) (room : closedBall b δ ⊆ ball 0 R)
    (Y : ℕ → Space 3) (cy : Tendsto Y atTop (𝓝 b)) (seq : ∀ n, Y n ∈ ball (0 : Space 3) R)
    (positive : ∀ n, 0<σ*height (Y n)) (square : ∀ n, OffPieceIncidenceSquare R δ E U F (Y n)) :
    ∃ (p : ℝ×ℝ) (r M : ℝ) (η : ℕ → (ℝ×ℝ) → ℝ), 0<r ∧
      ball (gridPoint p.1 p.2) r ⊆ ball (0 : Space 3) R ∧ LocalRuledSheets (ball (gridPoint p.1 p.2) r) F σ η M := by
  have extraction (n : ℕ) := double_chord_strip_from_incidence_square
    (cu.continuousOn isOpen_ball) (cf.continuousOn isOpen_ball) flatU flatF (seq n) (positive n)
    (square n).e (square n).base (square n).D (square n).V (square n).interval (square n).equation
    (square n).anchors (square n).stem (square n).stem_quadric (square n).extreme
    (square n).continuous (square n).transverse (square n).double_affine (square n).double_quadric
  choose s sJ C strip using extraction
  exact local_sheets_from_selected_incidence_stems dp cu cf flatU flatF inside piece room cy (fun n => (square n).e)
    (fun n => (square n).base) s (fun n => (square n).bounded (interior_subset (sJ n)))
    (fun n => (square n).D (s n)) (fun n => (square n).stem _ (sJ n))
    (fun n => (square n).V (s n)) C strip (fun n => (square n).double_flat _ (sJ n))

/-- Pointwise off-piece extremal exclusion. The two inputs are a
fixed-width incidence square at nearby off-piece extremes, and the
positive-sheet obstruction in either orientation. -/
theorem extreme_exclusion_of_incidence_squares {R δ : ℝ} {E N : Set (Space 3)} {U F : Space 3 → ℝ}
    (dp : 0<δ) (cu : ConvexOn ℝ (ball 0 R) U) (cf : ConvexOn ℝ (ball 0 R) F)
    (flatU : ∀ y ∈ ball (0 : Space 3) R, height y=0 → ∀ v ∈ flatDirectionsOn (ball 0 R) U y, graphRulingDirection 0 y v)
    (flatF : ∀ y ∈ ball (0 : Space 3) R, height y=0 → ∀ v ∈ flatDirectionsOn (ball 0 R) F y, graphRulingDirection 1 y v)
    {b : Space 3} (op : IsOpen N) (base : b∈N) (inc : N ⊆ ball (0 : Space 3) R)
    (piece : height b=0) (room : closedBall b δ ⊆ ball 0 R)
    (squares : ∀ y ∈ E ∩ N, height y≠0 → Nonempty (OffPieceIncidenceSquare R δ E U F y))
    (positive : ∀ (G : Space 3 → ℝ), (G=F ∨ G=F ∘ sheetReflection) → ∀ p : ℝ×ℝ, ∀ r : ℝ, 0<r →
      ball (gridPoint p.1 p.2) r ⊆ ball (0 : Space 3) R → ∀ η M, ¬LocalRuledSheets (ball (gridPoint p.1 p.2) r) G 1 η M) :
    b ∉ closure (E \ {y | height y=0}) := by
  intro adherent
  obtain ⟨σ,Y,sign,cy,seq⟩ := one_sided_sequence_of_closure op base adherent
  have square (n : ℕ) := squares (Y n) (seq n).1 (fun zero => by simpa [zero] using (seq n).2)
  obtain ⟨p,r,M,η,rp,win,result⟩ := sheets_of_incidence_squares dp cu cf flatU flatF (inc base) piece room
    Y cy (fun n => inc (seq n).1.2) (fun n => (seq n).2) (fun n => (square n).some)
  exact no_signed_sheets_of_positive_obstruction sign positive rp win result

end AFEquality.Parabolic
