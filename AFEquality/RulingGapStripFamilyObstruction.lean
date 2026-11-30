/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapStripFamilyRectangle
import AFEquality.RulingGapStripFamilyReflection

/-! The geometric implication for off-quadric exclusion: the approaching
double chords, sampled on a fixed closed subinterval, give a complete
positive sheet sequence for one of the two reflected configurations. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology

/-- Produce full locally comparable ruled sheets from chords.
No equation, height function, graph, or height-ratio estimate over the
rectangle is supplied to this result. -/
theorem local_sheets_of_approaching_double_chords {R σ δ A B L H a b l h ρ g : ℝ}
    {E : Set (Space 3)} {F : Space 3 → ℝ} (conv : ConvexOn ℝ (ball 0 R) F)
    (left : L<A) (right : B<H) (ab : A<B) (lh : l<h) (time : a≤b)
    (sub : Icc a b ⊆ Ioo (-δ) δ) (clear : 0<ρ) (margin : 0<g)
    (W : ℕ → Space 3) (D : ℕ → Sphere 3) (V : ℕ → ℝ → Sphere 3) (C : ℕ → Fin 10 → ℝ)
    (strips : ∀ n, DoubleChordStrip R σ δ E F (W n) (D n) (V n) (C n))
    (only : ∀ n, ∀ t ∈ Icc a b, ∀ z ∈ flatDirectionsOn (ball 0 R) F (W n+t • (D n).val), ∃ s : ℝ, z=s • (V n t).val)
    (samples : ∀ n, ∀ t ∈ Icc a b, ∀ s ∈ ({L,H} : Set ℝ),
      ball (gridPoint s ((W n+t • (D n).val) 1)) ρ ⊆ ball (0 : Space 3) R)
    (ends : ∀ᶠ n in atTop, (W n+a • (D n).val) 1+g≤l ∧ h≤(W n+b • (D n).val) 1-g)
    (patch : ∀ s ∈ Ioo A B, ∀ t ∈ Ioo l h, gridPoint s t ∈ ball (0 : Space 3) R)
    (converge : ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ t ∈ Icc a b, hausdorffDist
      (ballLineChord R (W n+t • (D n).val) (V n t)) (horizontalRulingChord R ((W n+t • (D n).val) 1))<ε) :
    ∃ (p : ℝ×ℝ) (r M : ℝ) (η : ℕ → (ℝ×ℝ) → ℝ), p ∈ Ioo A B ×ˢ Ioo l h ∧ 0<r ∧
      ball (gridPoint p.1 p.2) r ⊆ ball (0 : Space 3) R ∧ LocalRuledSheets (ball (gridPoint p.1 p.2) r) F σ η M := by
  let X (n : ℕ) (t : ℝ) := W n+t • (D n).val
  have xc (n) : Continuous (X n) := by unfold X; fun_prop
  have coverage : ∀ᶠ n in atTop, Ioo l h ⊆ (fun t => X n t 1) '' Icc a b := by
    filter_upwards [ends] with n edge t ti
    have c : Continuous (fun t => X n t 1) := (PiLp.continuous_apply 2 _ 1).comp (xc n)
    apply intermediate_value_Icc time c.continuousOn
    change (W n+a • (D n).val) 1≤t ∧ t≤(W n+b • (D n).val) 1
    constructor <;> linarith [edge.1,edge.2,ti.1,ti.2]
  obtain ⟨k,η,_,cont,small,bound,thin,graph⟩ := graphs_of_converging_line_strips left right ab lh time clear margin
    (θ:=1) zero_lt_one X V (fun n t ti => ((strips n).extreme t (sub ti)).2) samples
    (fun n => (xc n).continuousOn) (fun n => (strips n).direction_continuous.mono sub)
    ends coverage patch converge C (fun n => (strips n).polynomial_ne) (fun n t ti => (strips n).polynomial t (sub ti))
  obtain ⟨j,p,r,M,_,pr,rp,inc,sheets⟩ := local_sheets_from_double_chord_strips conv (isCompact_Icc.prod isCompact_Icc)
    ab lh (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) (fun z hx => patch _ hx.1 _ hx.2)
    (fun _ => δ) (W ∘ k) (D ∘ k) (V ∘ k) (C ∘ k) η (fun n => strips _) (fun _ => Icc a b) (fun _ => sub)
    (fun n => only _) cont small bound thin graph
  exact ⟨p,r,M,η ∘ j,pr,rp,inc,sheets⟩

/-- Reduction of either sign to the positive-sheet
obstruction, for the original potential or the reflected potential
as appropriate. -/
theorem no_signed_sheets_of_positive_obstruction {R σ : ℝ} {F : Space 3 → ℝ} (sign : σ=1 ∨ σ= -1)
    (positive : ∀ (G : Space 3 → ℝ), (G=F ∨ G=F ∘ sheetReflection) → ∀ p : ℝ×ℝ, ∀ r : ℝ, 0<r →
      ball (gridPoint p.1 p.2) r ⊆ ball (0 : Space 3) R → ∀ η M, ¬LocalRuledSheets (ball (gridPoint p.1 p.2) r) G 1 η M)
    {p : ℝ×ℝ} {r M : ℝ} (rp : 0<r) (inc : ball (gridPoint p.1 p.2) r ⊆ ball (0 : Space 3) R)
    {η : ℕ → (ℝ×ℝ) → ℝ} (sheet : LocalRuledSheets (ball (gridPoint p.1 p.2) r) F σ η M) : False := by
  rcases sign with rfl|rfl
  · exact positive F (Or.inl rfl) p r rp inc η M sheet
  · have ref := sheet.reflect
    rw [sheetReflection_ball] at ref
    apply positive (F ∘ sheetReflection) (Or.inr rfl) (-p.1,p.2) r rp _ _ M ref
    intro x hx
    have move : sheetReflection x ∈ ball (gridPoint p.1 p.2) r := by
      change x ∈ sheetReflection ⁻¹' ball (gridPoint p.1 p.2) r
      rwa [sheetReflection_ball]
    have inside := mem_ball.mp (inc move)
    apply mem_ball.mpr
    calc dist x 0 = dist (sheetReflection x) (sheetReflection 0) := (sheetReflection_distance _ _).symm
         _ < R := by rwa [sheetReflection.map_zero]

end AFEquality.Parabolic
