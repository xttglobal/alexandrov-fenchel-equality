/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ThreeDimensionalSupport

/-! Passing lower support bounds for bodies back to mixed Monge–Ampère
mass on an arbitrary open convexity domain. -/

noncomputable section
namespace AFEquality
open Set Metric MeasureTheory Module Extrusion
open scoped Topology

theorem local_flat_eq_of_agree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω U V : Set E} (ho : IsOpen Ω) (hu : IsOpen U) (hv : IsOpen V)
    (inc : V ⊆ Ω) (inc' : V ⊆ U) {x : E} (hx : x ∈ V) {f g : E → ℝ}
    (fc : ConvexOn ℝ Ω f) (gc : ConvexOn ℝ U g) (rep : EqOn f g V) :
    flatDirectionsOn Ω f x = flatDirectionsOn U g x := by
  rw [← flatDirectionsOn_restrict ho fc hv inc hx,← flatDirectionsOn_restrict hu gc hv inc' hx]
  ext d
  constructor
  · rintro ⟨t,ht,ha,hb,h⟩
    exact ⟨t,ht,ha,hb,by rwa [← rep ha,← rep hb,← rep hx]⟩
  · rintro ⟨t,ht,ha,hb,h⟩
    exact ⟨t,ht,ha,hb,by rwa [rep ha,rep hb,rep hx]⟩

theorem mixedMass_pos_of_local_support {m : ℕ} {ι : Type*} (σ : Fin (m+1) → ι)
    {Ω D : Set (Space (m+1))}
    (ho : IsOpen Ω) (hd : IsOpen D) (comp : IsCompact (closure D)) (inc : closure D ⊆ Ω)
    (f : ι → Space (m+1) → ℝ) (hf : ∀ j, ConvexOn ℝ Ω (f j)) {x : Space (m+1)}
    (hx : x ∈ D) (ext : ∀ I : Finset (Fin (m+1)), I.Nonempty →
      finrank ℝ (Submodule.span ℝ (flatDirectionsOn Ω (∑ j ∈ I, f (σ j)) x)) + I.card ≤ m+1)
    (support : ∀ (i : Fin (m+2)) (B : ι → Body (m+2)),
      (∀ j, flatDirectionsOn univ (chartFunction i (B (σ j))) x = flatDirectionsOn Ω (f (σ j)) x) →
      gnomonic i x ∈ extremeDirections (B ∘ σ) →
      gnomonic i x ∈ (mixedAreaMeasure (B ∘ σ)).toMeasure.support) :
    0 < mixedMongeAmpereMass Ω D (f ∘ σ) := by
  let i : Fin (m+2) := 0
  choose B _ rep using fun j => exists_body_chart_eqOn i ho comp inc (hf j) ⟨x,subset_closure hx⟩
  let C := B ∘ σ
  let F := f ∘ σ
  let G (j : Fin (m+1)) := chartFunction i (C j)
  have flats (j) : flatDirectionsOn univ (G j) x = flatDirectionsOn Ω (F j) x :=
    local_flat_eq_of_agree isOpen_univ ho hd (subset_univ _) (subset_closure.trans inc) hx
      (convexOn_chartFunction i _) (hf (σ j)) ((rep (σ j)).mono subset_closure)
  have transfer (I : Finset (Fin (m+1))) :
      symmetricFlatDirections (∑ j ∈ I, G j) x = flatDirectionsOn Ω (∑ j ∈ I, F j) x := by
    rw [← flatDirectionsOn_univ]
    ext d
    rw [flatDirectionsOn_sum isOpen_univ convex_univ (mem_univ x) G (fun _ => convexOn_chartFunction i _) I d,
      flatDirectionsOn_sum ho (hf (σ 0)).1 (inc (subset_closure hx)) F (fun j => hf (σ j)) I d]
    simp only [flats]
  have localExtreme : x ∈ functionExtremePoints G := by
    intro I hI
    rw [transfer]
    exact ext I hI
  have dir := (gnomonic_extreme_iff i C x).mpr localExtreme
  have inSupp := support i B flats dir
  have positive := (Measure.mem_support_iff_forall _).mp inSupp (gnomonic i '' D)
    (((isOpenMap_gnomonic i) D hd).mem_nhds (mem_image_of_mem _ hx))
  have mass := mixedMass_eq_of_agree_near ho isOpen_univ hd (subset_closure.trans inc) (subset_univ _)
    (Subset.rfl : D ⊆ D) F G (fun j => hf (σ j)) (fun _ => convexOn_chartFunction i _)
    (hf (σ 0)).1 convex_univ (fun j => ((rep (σ j)).mono subset_closure).symm)
  rw [mass,mixed_chart_measure_open i C hd]
  apply lt_of_le_of_ne ENNReal.toReal_nonneg
  intro zero
  exact positive.ne' ((chartWeighted_null_iff i _ _).mp ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp zero.symm))

theorem mixedMass_pos_of_support_pattern {m : ℕ} {ι : Type*} (σ : Fin (m+1) → ι)
    {Ω D : Set (Space (m+1))}
    (ho : IsOpen Ω) (hd : IsOpen D) (comp : IsCompact (closure D)) (inc : closure D ⊆ Ω)
    (f : ι → Space (m+1) → ℝ) (hf : ∀ j, ConvexOn ℝ Ω (f j)) {x : Space (m+1)}
    (hx : x ∈ D) (ext : ∀ I : Finset (Fin (m+1)), I.Nonempty →
      finrank ℝ (Submodule.span ℝ (flatDirectionsOn Ω (∑ j ∈ I, f (σ j)) x)) + I.card ≤ m+1)
    (support : ∀ B : ι → Body (m+2), SchneiderFor (B ∘ σ)) :
    0 < mixedMongeAmpereMass Ω D (f ∘ σ) := by
  apply mixedMass_pos_of_local_support σ ho hd comp inc f hf hx ext
  intro i B _ dir
  obtain ⟨ν,hν,eq⟩ := support B
  rw [(mixedAreaMeasure_represents _).unique hν,eq]
  exact subset_closure dir

/-- Positive mixed mass for an entry repeated in all but one slot, in every
dimension. A repeated input uses one local body representative in all its slots. -/
theorem lower_one_distinct {m : ℕ} {Ω D : Set (Space (m+1))} (ho : IsOpen Ω) (hd : IsOpen D)
    (comp : IsCompact (closure D)) (inc : closure D ⊆ Ω) (f g : Space (m+1) → ℝ)
    (hf : ConvexOn ℝ Ω f) (hg : ConvexOn ℝ Ω g) {x : Space (m+1)} (hx : x ∈ D)
    (ext : ∀ I : Finset (Fin (m+1)), I.Nonempty → finrank ℝ
      (Submodule.span ℝ (flatDirectionsOn Ω (∑ j ∈ I, (Fin.cons g (fun _ : Fin m => f) :
        Fin (m+1) → Space (m+1) → ℝ) j) x)) + I.card ≤ m+1) :
    0 < mixedMongeAmpereMass Ω D (Fin.cons g (fun _ : Fin m => f)) := by
  let σ : Fin (m+1) → Bool := Fin.cons true (fun _ => false)
  let F : Bool → Space (m+1) → ℝ := fun b => if b then g else f
  have rep {α : Type} (B : Bool → α) : B ∘ σ = Fin.cons (B true) (fun _ : Fin m => B false) :=
    funext fun j => Fin.cases rfl (fun _ => rfl) j
  have eq : F ∘ σ = Fin.cons g (fun _ : Fin m => f) := rep F
  rw [← eq]
  apply mixedMass_pos_of_support_pattern σ ho hd comp inc F (fun b => by cases b <;> first | exact hf | exact hg) hx
  · intro I hi
    change finrank ℝ (Submodule.span ℝ (flatDirectionsOn Ω (∑ j ∈ I, (F ∘ σ) j) x)) + I.card ≤ m+1
    rw [eq]
    exact ext I hi
  · intro B
    rw [rep]
    exact schneiderFor_one_distinct m _ _

/-- Positive planar mixed mass at extreme points, on any relatively compact open
region of the convexity domain. -/
theorem lower_two_open {Ω D : Set (Space 2)} (ho : IsOpen Ω) (hd : IsOpen D)
    (comp : IsCompact (closure D)) (inc : closure D ⊆ Ω) (F : Fin 2 → Space 2 → ℝ)
    (hf : ∀ j, ConvexOn ℝ Ω (F j)) {x : Space 2} (hx : x ∈ D)
    (ext : ∀ I : Finset (Fin 2), I.Nonempty →
      finrank ℝ (Submodule.span ℝ (flatDirectionsOn Ω (∑ j ∈ I, F j) x)) + I.card ≤ 2) :
    0 < mixedMongeAmpereMass Ω D F :=
  mixedMass_pos_of_support_pattern id ho hd comp inc F hf hx ext schneider_three

end AFEquality
