/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BlockPresentations
import AFEquality.SignedCriticalBlocks

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {m q d k : ℕ}

theorem reordered_block_equal_integrals_iff (hm : m=q+d) (S : Submodule ℝ (Space (m+1)))
    (s : Module.finrank ℝ S = d+1) (c : Module.finrank ℝ Sᗮ=q) (F : Fin m → Body (m+1))
    (R : Fin q → Body (m+1)) (A : Fin d → Body (d+1)) (v : Fin d → Space (m+1))
    (perm : (List.ofFn F).Perm (List.ofFn R ++ List.ofFn (fun j => includeBody S s (A j)+pointBody (v j))))
    (M N : Body (d+1)) :
    ((∫ w, sphereSupport (includeBody S s M) w ∂(mixedAreaMeasure F)) =
      ∫ w, sphereSupport (includeBody S s N) w ∂(mixedAreaMeasure F)) ↔
      mixedVolume (Fin.cons M A)*mixedVolume (orthogonalBody Sᗮ c ∘ R) =
        mixedVolume (Fin.cons N A)*mixedVolume (orthogonalBody Sᗮ c ∘ R) := by
  subst m
  rw [area_of_block_presentation S s F R A v perm]
  rw [blockArea,(mixedAreaMeasure_represents _).2,(mixedAreaMeasure_represents _).2]
  have h : ((q+d+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have b : ((q+d+1).choose (d+1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : d+1 ≤ q+d+1)).ne'
  rw [mul_right_inj' h,← block_volume_test S s c R A M,← block_volume_test S s c R A N,mul_right_inj' b]

theorem selected_area_functional (C : Fin k → Body (k+2)) (I : Finset (Fin k))
    (d : collectionRank C I=I.card+1) (G : Fin k → Body (k+2)) (X : Body (k+2))
    (A : Fin I.card → Body (I.card+1)) (v : Fin I.card → Space (k+2))
    (slots : ∀ j, G (I.orderEmbOfFin rfl j)=includeBody (collectionSpan C I) d (A j)+pointBody (v j))
    (M N : Body (I.card+1)) :
    let S := collectionSpan C I
    let π := orthogonalBody Sᗮ (critical_complement_dimension C I d)
    let vol := mixedVolume (Fin.cons (π X) (π ∘ G ∘ Iᶜ.orderEmbOfFin rfl))
    (∫ w, (sphereSupport (includeBody S d M) w - sphereSupport (includeBody S d N) w)
      ∂(mixedAreaMeasure (Fin.cons X G))) = 0 ↔ mixedVolume (Fin.cons M A)*vol=mixedVolume (Fin.cons N A)*vol := by
  dsimp only
  let S := collectionSpan C I
  let R : Fin (Iᶜ.card+1) → Body (k+2) := Fin.cons X (G ∘ Iᶜ.orderEmbOfFin rfl)
  let π := orthogonalBody Sᗮ (critical_complement_dimension C I d)
  have rmap : π ∘ R = Fin.cons (π X) (π ∘ G ∘ Iᶜ.orderEmbOfFin rfl) := funext fun j =>
    Fin.cases rfl (fun _ => rfl) j
  have ccard : Iᶜ.card + I.card = k := by simp
  have hperm := (partition_list G I).cons X
  have g : G ∘ I.orderEmbOfFin rfl = fun j => includeBody S d (A j)+pointBody (v j) := funext slots
  rw [g] at hperm
  have id := reordered_block_equal_integrals_iff (q:=Iᶜ.card+1) (d:=I.card) (by omega : k+1=Iᶜ.card+1+I.card)
    S d (critical_complement_dimension C I d) (Fin.cons X G) R A v
    (by simpa only [R,List.ofFn_cons,List.cons_append] using hperm) M N
  change _ ↔ _*mixedVolume (π ∘ R)=_*mixedVolume (π ∘ R) at id
  rw [rmap] at id
  have int (K : Body (k+2)) := (sphereSupport K).continuous.integrable_of_hasCompactSupport
    (μ:=(mixedAreaMeasure (Fin.cons X G)).toMeasure) (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (int _) (int _),sub_eq_zero]
  exact id

theorem unchanged_block_integral_zero (C : Fin k → Body (k+2)) (I : BlockIndex C)
    (g : BalancedBlock I) (G : Fin k → Body (k+2)) (X : Body (k+2)) (same : ∀ j ∈ I.val, G j=C j) :
    (∫ w : Sphere (k+2), g.eval w.val ∂(mixedAreaMeasure (Fin.cons X G)))=0 := by
  let S := collectionSpan C I.val
  have inside (j : Fin I.val.card) : (affineSpan ℝ (C (I.val.orderEmbOfFin rfl j) : Set (Space (k+2)))).direction ≤ S :=
    Finset.le_sup (f:=fun i => (affineSpan ℝ (C i : Set (Space (k+2)))).direction) (I.val.orderEmbOfFin_mem _ j)
  choose v hv using fun j => translated_include_projection S I.property.2.1 (C (I.val.orderEmbOfFin rfl j)) (inside j)
  exact (selected_area_functional C I.val I.property.2.1 G X I.references v
    (fun j => (same _ (I.val.orderEmbOfFin_mem _ j)).trans (hv j)) g.P g.Q).mpr
    (congrArg (·*_) g.balance)

theorem repeated_block_intrinsic_mean_zero (C : Fin k → Body (k+2)) (I : BlockIndex C)
    (g : BalancedBlock I) (P : Body (I.val.card+1)) (X : Body (k+2))
    (pos : let π := orthogonalBody (collectionSpan C I.val)ᗮ (critical_complement_dimension C I.val I.property.2.1)
      0 < mixedVolume (Fin.cons (π X) (π ∘ C ∘ I.valᶜ.orderEmbOfFin rfl)))
    (nul : (∫ w : Sphere (k+2), g.eval w.val
      ∂(mixedAreaMeasure (Fin.cons X (replaceCriticalBlock C I.val I.property.2.1 P))))=0) :
    (∫ w : Sphere (I.val.card+1), (sphereSupport g.P w-sphereSupport g.Q w)
      ∂(mixedAreaMeasure (fun _ : Fin I.val.card => P))) = 0 := by
  let G := replaceCriticalBlock C I.val I.property.2.1 P
  have slots (j : Fin I.val.card) : G (I.val.orderEmbOfFin rfl j) =
      includeBody (collectionSpan C I.val) I.property.2.1 P+pointBody 0 := by
    change replaceCriticalBlock C I.val I.property.2.1 P (I.val.orderEmbOfFin rfl j)=_+0
    rw [replaceCriticalBlock,if_pos (I.val.orderEmbOfFin_mem rfl j),add_zero]
  have rest : G ∘ I.valᶜ.orderEmbOfFin rfl = C ∘ I.valᶜ.orderEmbOfFin rfl :=
    funext fun j => if_neg (Finset.mem_compl.mp (I.valᶜ.orderEmbOfFin_mem _ j))
  have eq := (selected_area_functional C I.val I.property.2.1 G X (fun _ => P) (fun _ => 0) slots g.P g.Q).mp nul
  dsimp only at eq pos
  rw [rest] at eq
  have vol := mul_right_cancel₀ pos.ne' eq
  have int (K : Body (I.val.card+1)) := (sphereSupport K).continuous.integrable_of_hasCompactSupport
    (μ:=(mixedAreaMeasure (fun _ : Fin I.val.card => P)).toMeasure) (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (int _) (int _),(mixedAreaMeasure_represents _).2,(mixedAreaMeasure_represents _).2,vol,sub_self]

end AFEquality.SubspaceProduct
