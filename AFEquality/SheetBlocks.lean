/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CoordinateBoxFaces
import AFEquality.SheetVesselPullback

/-! Fixed compact and open rectangular windows in the rescaled chart. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology

def sheetBlock (l T : ℝ) := {x : Space 3 | |x 0|≤l ∧ |x 1|≤T ∧ |x 2|≤T}
def sheetOpenBlock (l T : ℝ) := {x : Space 3 | |x 0|<l ∧ |x 1|<T ∧ |x 2|<T}

theorem sheetBlock_compact (l T : ℝ) : IsCompact (sheetBlock l T) := by
  have eq : sheetBlock l T=centeredBox 0 ![l,T,T] := by
    ext x
    rw [mem_centeredBox]
    change _ ↔ ∀ j : Fin 3, 0-(![l,T,T] j) ≤ x j ∧ x j ≤ 0+(![l,T,T] j)
    simp only [zero_sub,zero_add,← abs_le]
    constructor
    · intro h j
      fin_cases j <;> first | exact h.1 | exact h.2.1 | exact h.2.2
    · exact fun h => ⟨h 0,h 1,h 2⟩
  rw [eq]
  exact isCompact_coordinateBox _ _

theorem sheetOpenBlock_open (l T : ℝ) : IsOpen (sheetOpenBlock l T) :=
  (isOpen_lt (PiLp.continuous_apply 2 _ (0:Fin 3)).abs continuous_const).inter
    ((isOpen_lt (PiLp.continuous_apply 2 _ (1:Fin 3)).abs continuous_const).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ (2:Fin 3)).abs continuous_const))

theorem sheetOpenBlock_convex (l T : ℝ) : Convex ℝ (sheetOpenBlock l T) := by
  have eq : sheetOpenBlock l T = ((EuclideanSpace.projₗ (𝕜:=ℝ) (0:Fin 3)) ⁻¹' Ioo (-l) l) ∩
      ((EuclideanSpace.projₗ (𝕜:=ℝ) (1:Fin 3)) ⁻¹' Ioo (-T) T) ∩
      ((EuclideanSpace.projₗ (𝕜:=ℝ) (2:Fin 3)) ⁻¹' Ioo (-T) T) := by
    ext x
    change (|x 0|<l ∧ |x 1|<T ∧ |x 2|<T) ↔ (x 0∈Ioo (-l) l ∧ x 1∈Ioo (-T) T) ∧ x 2∈Ioo (-T) T
    simp only [abs_lt,mem_Ioo,and_assoc]
  rw [eq]
  exact (((convex_Ioo ..).linear_preimage _).inter ((convex_Ioo ..).linear_preimage _)).inter ((convex_Ioo ..).linear_preimage _)

theorem sheetBlock_subset_open {a b T S : ℝ} (ab : a<b) (ts : T<S) : sheetBlock a T ⊆ sheetOpenBlock b S :=
  fun _ h => ⟨h.1.trans_lt ab,h.2.1.trans_lt ts,h.2.2.trans_lt ts⟩

theorem sheetOpenBlock_subset {a T : ℝ} : sheetOpenBlock a T ⊆ sheetBlock a T :=
  fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩

/-- All dilations with center in the compact bend-selection interval send
a fixed finite cylinder into the original open graph patch at small scales. -/
theorem sheetDilation_uniform_in_patch {N : Set (Space 3)} (op : IsOpen N) {a l T : ℝ}
    (patch : ∀ s∈Icc (-l) l, ∀ t∈Icc (-2*a) (2*a), gridPoint s t∈N) :
    ∃ ε : ℝ, 0<ε ∧ ∀ δ, |δ|<ε → ∀ c∈Icc (-2*a) (2*a), MapsTo (sheetDilation c δ) (sheetBlock l T) N := by
  let K := (Icc (-2*a) (2*a)) ×ˢ sheetBlock l T
  let M (v : ℝ × ℝ × Space 3) := sheetDilation v.2.1 v.1 v.2.2
  have cm : Continuous M := by unfold M sheetDilation xyz; fun_prop
  have cover : ({0}:Set ℝ) ×ˢ K ⊆ M ⁻¹' N := by
    rintro ⟨d,c,x⟩ ⟨hd,hc,hx⟩
    obtain rfl := mem_singleton_iff.mp hd
    have e : M (0,c,x)=gridPoint (x 0) c := by ext j; fin_cases j <;> simp [M,sheetDilation,gridPoint,mul_comm]
    change M (0,c,x)∈N
    rw [e]
    exact patch (x 0) (abs_le.mp hx.1) c hc
  obtain ⟨O,U,hO,_,zero,inner,hit⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_Icc.prod (sheetBlock_compact l T)) (op.preimage cm) cover
  obtain ⟨ε,ep,ball⟩ := Metric.isOpen_iff.mp hO 0 (zero (mem_singleton 0))
  exact ⟨ε,ep,fun d hd c hc x hx => hit (show (d,c,x)∈O×ˢU from ⟨ball (by simpa [mem_ball,Real.dist_eq] using hd),inner ⟨hc,hx⟩⟩)⟩

end AFEquality.Parabolic
