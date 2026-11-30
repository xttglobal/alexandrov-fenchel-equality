/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawFrame
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Maps.Proper.Basic

/-! The extreme set is locally a Gδ set. A failure of one of its
flat-rank inequalities has a compact witness consisting of an orthonormal
frame and a positive midpoint scale for each frame vector. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module RuledQuadric Extrusion
open scoped Topology RealInnerProductSpace

private abbrev FrameData {k : ℕ} (N : Fin k → ℕ) :=
  (i : Fin k) → Sphere 3 × Icc (1/((N i : ℝ)+1)) ((N i : ℝ)+1)

private def flatFrame {k : ℕ} (f : Space 3 → ℝ) (N : Fin k → ℕ) (x : Space 3) : Prop :=
  ∃ p : FrameData N, Orthonormal ℝ (fun i => (p i).1.val) ∧
    ∀ i, f (x+(p i).2.val • (p i).1.val)+f (x-(p i).2.val • (p i).1.val)=2*f x

private theorem closed_flatFrame {k : ℕ} (f : Space 3 → ℝ) (cf : Continuous f) (N : Fin k → ℕ) :
    IsClosed {x | flatFrame f N x} := by
  let P := Space 3 × FrameData N
  let d (i : Fin k) (z : P) := (z.2 i).1.val
  let t (i : Fin k) (z : P) := (z.2 i).2.val
  have cd i : Continuous (d i) := continuous_subtype_val.comp (continuous_fst.comp ((continuous_apply i).comp continuous_snd))
  have ct i : Continuous (t i) := continuous_subtype_val.comp (continuous_snd.comp ((continuous_apply i).comp continuous_snd))
  let H := {z : P | (∀ i j, ⟪d i z,d j z⟫=if i=j then (1:ℝ) else 0) ∧
    ∀ i, f (z.1+t i z • d i z)+f (z.1-t i z • d i z)=2*f z.1}
  have hH : IsClosed H := by
    apply IsClosed.inter (s₁ := {z : P | ∀ i j, ⟪d i z,d j z⟫=if i=j then (1:ℝ) else 0})
      (s₂ := {z : P | ∀ i, f (z.1+t i z • d i z)+f (z.1-t i z • d i z)=2*f z.1})
    · simp only [setOf_forall]
      exact isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_eq ((cd i).inner (cd j)) continuous_const))
    · simp only [setOf_forall]
      exact isClosed_iInter (fun i => isClosed_eq ((cf.comp (continuous_fst.add ((ct i).smul (cd i)))).add
        (cf.comp (continuous_fst.sub ((ct i).smul (cd i))))) (continuous_const.mul (cf.comp continuous_fst)))
  have eq : Prod.fst '' H = {x | flatFrame f N x} := by
    ext x
    constructor
    · rintro ⟨⟨y,p⟩,⟨ort,sc⟩,rfl⟩
      exact ⟨p,orthonormal_iff_ite.mpr ort,sc⟩
    · rintro ⟨p,ort,sc⟩
      exact ⟨(x,p),⟨orthonormal_iff_ite.mp ort,sc⟩,rfl⟩
  rw [← eq]
  exact isClosedMap_fst_of_compactSpace _ hH

private theorem flat_rank_frame (f : Space 3 → ℝ) (cv : ConvexOn ℝ univ f) (x : Space 3) (k : ℕ) :
    k≤finrank ℝ (Submodule.span ℝ (symmetricFlatDirections f x)) ↔ ∃ N : Fin k → ℕ, flatFrame f N x := by
  let T := Submodule.span ℝ (symmetricFlatDirections f x)
  have coe : (T : Set (Space 3))=symmetricFlatDirections f x := by
    dsimp only [T]
    rw [← flatDirectionsOn_univ]
    exact gapFlatSpace_coe isOpen_univ cv (mem_univ x)
  constructor
  · intro lower
    let emb : Fin k ↪ Fin (finrank ℝ T) := Fin.castLEEmb lower
    let d (i : Fin k) : Space 3 := (stdOrthonormalBasis ℝ T (emb i)).val
    have ort : Orthonormal ℝ d := ((stdOrthonormalBasis ℝ T).orthonormal.comp emb emb.injective).comp_linearIsometry T.subtypeₗᵢ
    have witness (i : Fin k) : ∃ t : ℝ, 0<t ∧ f (x+t • d i)+f (x-t • d i)=2*f x := by
      change d i∈symmetricFlatDirections f x
      rw [← coe]
      exact (stdOrthonormalBasis ℝ T (emb i)).property
    choose τ tp flat using witness
    choose N hi using (fun i => exists_nat_gt (max (τ i) (1/τ i)))
    have bounds (i : Fin k) : τ i∈Icc (1/((N i : ℝ)+1)) ((N i : ℝ)+1) := by
      have up := (le_max_left (τ i) _).trans_lt (hi i)
      have inv := (le_max_right (τ i) _).trans_lt (hi i)
      have pos : 0<(N i : ℝ)+1 := by positivity
      refine ⟨(div_le_iff₀ pos).mpr ?_,by linarith⟩
      nlinarith [(div_lt_iff₀ (tp i)).mp inv,tp i]
    exact ⟨N,(fun i => (⟨d i,mem_sphere_zero_iff_norm.mpr (ort.norm_eq_one i)⟩,⟨τ i,bounds i⟩)),ort,flat⟩
  · rintro ⟨N,p,ort,flat⟩
    have mem (i : Fin k) : (p i).1.val∈T := Submodule.subset_span
      (show (p i).1.val ∈ symmetricFlatDirections f x from ⟨(p i).2.val,
        lt_of_lt_of_le (by positivity) (p i).2.property.1,flat i⟩)
    have lower := (linearIndependent_iff_card_le_finrank_span.mp ort.linearIndependent).trans
      (Submodule.finrank_mono (Submodule.span_le.mpr (range_subset_iff.mpr mem)))
    simpa [T] using lower

theorem isGδ_functionExtremePoints (G : Fin 3 → Space 3 → ℝ) (cv : ∀ j, ConvexOn ℝ univ (G j)) :
    IsGδ (functionExtremePoints G) := by
  let test (I : Finset (Fin 3)) := 4-I.card
  have test_rank (I : Finset (Fin 3)) :
      IsGδ {x | finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (∑ j ∈ I,G j) x)) < test I} := by
    let f := ∑ j ∈ I,G j
    have cf : ConvexOn ℝ univ f := by
      dsimp only [f]
      induction I using Finset.induction_on with
      | empty => rw [Finset.sum_empty]; exact convexOn_const (0:ℝ) convex_univ
      | insert j I hj ih => rw [Finset.sum_insert hj]; exact (cv j).add ih
    have top : {x | finrank ℝ (Submodule.span ℝ (symmetricFlatDirections f x)) < test I} =
        ⋂ N : Fin (test I) → ℕ, {x | flatFrame f N x}ᶜ := by
      ext x
      simp only [mem_setOf_eq,mem_iInter,mem_compl_iff,lt_iff_not_ge,flat_rank_frame f cf,not_exists]
    rw [show (∑ j ∈ I,G j)=f from rfl,top]
    exact IsGδ.iInter_of_isOpen fun N => (closed_flatFrame f (continuousOn_univ.mp (cf.continuousOn isOpen_univ)) N).isOpen_compl
  have eq : functionExtremePoints G = ⋂ I : {I : Finset (Fin 3) // I.Nonempty},
      {x | finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (∑ j ∈ I.val,G j) x)) < test I.val} := by
    ext x
    simp only [functionExtremePoints,mem_setOf_eq,mem_iInter,Subtype.forall,test]
    constructor <;> intro h I hi <;> specialize h I hi <;> have c := Finset.card_le_univ I <;> simp at c <;> omega
  rw [eq]
  exact IsGδ.iInter (fun I => test_rank I.val)

/-- The extreme points of the mixed-null tuple in any open part of its
ball form a Baire space. -/
theorem GapNullBall.isGδ_extreme_window {Ω F b R} (S : GapNullBall Ω F b R) {U : Set (Space 3)}
    (op : IsOpen U) (inc : U⊆ball b R) : IsGδ ({z | extremeOn Ω F z} ∩ U) := by
  obtain ⟨G,cv,_,same⟩ := S.global_entries
  have eq : {z | extremeOn Ω F z} ∩ U=functionExtremePoints G ∩ U := by
    ext z
    exact ⟨fun h => ⟨(same z (inc h.2)).mpr h.1,h.2⟩,fun h => ⟨(same z (inc h.2)).mp h.1,h.2⟩⟩
  rw [eq]
  exact (isGδ_functionExtremePoints G cv).inter op.isGδ

end AFEquality.Parabolic
