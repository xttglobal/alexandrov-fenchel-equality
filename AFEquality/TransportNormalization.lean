/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChartDeletionPath
import AFEquality.FacetKernelEndpoints
import AFEquality.WulffVariation

/-! Centering fine polytopal tests and their joint Hausdorff limits. -/

noncomputable section
namespace AFEquality
open Set Filter Matrix Metric SubspaceProduct FacetMatrix FacetMatrix.SimpleFacetChart
open scoped Topology Matrix RealInnerProductSpace NNReal
variable {m n k : ℕ}

theorem shell_norm_and_distance (R : Body n) {t : ℝ} (tn : 0 ≤ t)
    (shell : ∀ u : Sphere n, 1 ≤ h R u.val ∧ h R u.val ≤ 1+t) :
    (∀ x ∈ R, ‖x‖ ≤ 1+t) ∧ dist R (ballBody n) ≤ t := by
  have radius (x : Space n) (hx : x ∈ R) : ‖x‖ ≤ 1+t := by
    by_cases z : x = 0
    · simp [z]; linarith
    let u := unitDirection x z
    have repr : ‖x‖ • u.val = x := NormedSpace.norm_smul_normalize x
    have eq : ⟪u.val,x⟫ = ‖x‖ := by
      calc ⟪u.val,x⟫ = ⟪u.val,‖x‖ • u.val⟫ := congrArg (fun y => ⟪u.val,y⟫) repr.symm
           _ = ‖x‖ := by
             rw [real_inner_smul_right,inner_self_eq_one_of_norm_eq_one (mem_sphere_zero_iff_norm.mp u.property),mul_one]
    exact eq.ge.trans ((le_support R (innerSL ℝ u.val) hx).trans (shell u).2)
  have contain (x : Space n) (hx : x ∈ ballBody n) : x ∈ R := by
    apply mem_of_sphere_bounds
    intro u
    exact (le_support (ballBody _) (innerSL ℝ u.val) hx).trans ((h_unitBall u).le.trans (shell u).1)
  refine ⟨radius,hausdorffDist_le_of_mem_dist tn ?_ ?_⟩
  · intro x hx
    by_cases inB : x ∈ ballBody n
    · exact ⟨x,inB,(dist_self x).le.trans tn⟩
    have large : 1 < ‖x‖ := lt_of_not_ge (fun h => inB (mem_closedBall_zero_iff.mpr h))
    have nz := norm_ne_zero_iff.mp (zero_lt_one.trans large).ne'
    let u := unitDirection x nz
    refine ⟨u.val,sphere_subset_closedBall u.property,?_⟩
    have rep : ‖x‖ • u.val = x := NormedSpace.norm_smul_normalize x
    have diff : x-u.val = (‖x‖-1) • u.val := by rw [sub_smul,rep,one_smul]
    rw [dist_eq_norm,diff,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr large.le),
      mem_sphere_zero_iff_norm.mp u.property,mul_one]
    linarith only [radius x hx]
  · intro x hx
    exact ⟨x,contain x hx,(dist_self x).le.trans tn⟩

theorem support_lipschitz_of_radius (K : Body n) (R : ℝ≥0) (radius : ∀ x ∈ K, ‖x‖ ≤ R) :
    LipschitzWith R (h K) := by
  have upper (u v : Space n) : h K u-h K v ≤ (R:ℝ)*dist u v := by
    obtain ⟨x,hx,eq⟩ := support_attained K (innerSL ℝ u)
    have low : ⟪v,x⟫ ≤ h K v := le_support K (innerSL ℝ v) hx
    have cross := (real_inner_le_norm (u-v) x).trans (mul_le_mul_of_nonneg_left (radius x hx) (norm_nonneg _))
    change ⟪u,x⟫ = h K u at eq
    rw [inner_sub_left] at cross
    rw [dist_eq_norm]
    linarith only [eq,low,cross]
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [Real.dist_eq,abs_le]
  have rev := upper v u
  rw [dist_comm] at rev
  exact ⟨by linarith only [rev],upper u v⟩

theorem tendsto_af_pair {α : Type*} {l : Filter α} {P Q : α → Body (k+2)}
    {C : α → Fin k → Body (k+2)} {p q : Body (k+2)} {c : Fin k → Body (k+2)}
    (lp : Tendsto P l (𝓝 p)) (lq : Tendsto Q l (𝓝 q)) (lc : Tendsto C l (𝓝 c)) :
    Tendsto (fun i => afVolume (P i) (Q i) (C i)) l (𝓝 (afVolume p q c)) := by
  apply (continuous_mixedVolume (k+2)).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro j
  exact Fin.cases lp (Fin.cases lq (tendsto_pi_nhds.mp lc)) j

def transportCenter (X Y R : Body (k+2)) (P : Fin k → Body (k+2)) : ℝ :=
  (afVolume X R P-afVolume Y R P)/afVolume R R P

def transportTest (X Y R : Body n) (a : ℝ) : C(Sphere n,ℝ) :=
  sphereSupport X-sphereSupport Y-a • sphereSupport R

def transportEnergy (X Y R : Body (k+2)) (P : Fin k → Body (k+2)) (a : ℝ) : ℝ :=
  -(afVolume X X P-2*afVolume X Y P+afVolume Y Y P-a*(afVolume X R P-afVolume Y R P))

theorem transport_null_limits {X Y R : ℕ → Body (k+2)} {P : ℕ → Fin k → Body (k+2)}
    {K L : Body (k+2)} {C : Fin k → Body (k+2)}
    (xlim : Tendsto X atTop (𝓝 K)) (ylim : Tendsto Y atTop (𝓝 L))
    (rlim : Tendsto R atTop (𝓝 (ballBody _))) (plim : Tendsto P atTop (𝓝 C))
    (pos : 0 < afVolume (ballBody _) (ballBody _) C)
    (null : (mixedAreaMeasure (Fin.cons K C)).toMeasure = (mixedAreaMeasure (Fin.cons L C)).toMeasure) :
    let a := fun j => transportCenter (X j) (Y j) (R j) (P j)
    Tendsto a atTop (𝓝 0) ∧
    Tendsto (fun j => transportTest (X j) (Y j) (R j) (a j)) atTop (𝓝 (sphereSupport K-sphereSupport L)) ∧
    Tendsto (fun j => transportEnergy (X j) (Y j) (R j) (P j) (a j)) atTop (𝓝 0) := by
  intro a
  have eq := (area_eq_iff_pairings K L C).mp null
  have orth : afVolume K (ballBody _) C = afVolume L (ballBody _) C :=
    (afVolume_comm ..).trans ((eq _).trans (afVolume_comm ..))
  have diff := (tendsto_af_pair xlim rlim plim).sub (tendsto_af_pair ylim rlim plim)
  have zero : Tendsto a atTop (𝓝 0) := by
    simpa only [a,transportCenter,Pi.div_def,orth,sub_self,zero_div] using diff.div (tendsto_af_pair rlim rlim plim) pos.ne'
  have cont := (lipschitz_sphereSupport (k+2)).continuous
  refine ⟨zero,?_,?_⟩
  · simpa only [transportTest,Function.comp_apply,zero_smul,sub_zero] using
      ((cont.continuousAt.tendsto.comp xlim).sub (cont.continuousAt.tendsto.comp ylim)).sub
      (zero.smul (cont.continuousAt.tendsto.comp rlim))
  · have e := (((tendsto_af_pair xlim xlim plim).sub ((tendsto_const_nhds (x:=(2:ℝ))).mul
      (tendsto_af_pair xlim ylim plim))).add (tendsto_af_pair ylim ylim plim)).sub (zero.mul diff)
    have zeroq := ((primitive_signed_form_and_kernel C K L (ballBody _) pos orth).2).mpr null
    simpa only [transportEnergy,zero_mul,sub_zero,zeroq,neg_zero] using e.neg

namespace FacetMatrix.SimpleFacetChart
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem path_pair (A : SimpleFacetChart (m+3) ι) (b : A.Basis)
    (P : Fin (m+1) → Body (m+3)) (pP : ∀ i, IsPolytope (P i)) (rP : ∀ i, faceRefines A.body (P i))
    (X Y : Body (m+3)) (pY : IsPolytope Y) (rY : faceRefines A.body Y) :
    A.heights X ⬝ᵥ (A.pathMatrix b P *ᵥ A.heights Y) = afVolume X Y P := by
  rw [← Fin.cons_self_tail P,A.pathMatrix_cons]
  exact A.mixedMatrix_heights_pair b _ _ (pP _) (fun j => pP j.succ) (rP _)
    (fun j => rP j.succ) X Y pY rY

theorem centered_path_action (A : SimpleFacetChart (m+3) ι) (b : A.Basis)
    (P : Fin (m+1) → Body (m+3)) (pP : ∀ i, IsPolytope (P i)) (rP : ∀ i, faceRefines A.body (P i))
    (X Y : Body (m+3)) (pX : IsPolytope X) (pY : IsPolytope Y) (rX : faceRefines A.body X)
    (rY : faceRefines A.body Y) (pos : 0 < afVolume A.body A.body P) :
    let a := transportCenter X Y A.body P
    let z := A.heights X-A.heights Y-a • A.heights A.body
    z ⬝ᵥ A.pathMass P = 0 ∧ -(z ⬝ᵥ (A.pathMatrix b P *ᵥ z)) = transportEnergy X Y A.body P a := by
  intro a z
  have mul : a*afVolume A.body A.body P = afVolume X A.body P-afVolume Y A.body P := div_mul_cancel₀ _ pos.ne'
  have mass : A.pathMass P = A.pathMatrix b P *ᵥ A.heights A.body := by
    rw [←Fin.cons_self_tail P,A.pathMatrix_cons,A.pathMass_cons b]
  have hx := A.path_pair b P pP rP
  constructor
  · rw [mass]
    dsimp only [z]
    rw [sub_dotProduct,sub_dotProduct,smul_dotProduct,smul_eq_mul,hx _ _ A.poly (.refl _),
      hx _ _ A.poly (.refl _),hx _ _ A.poly (.refl _),mul,sub_self]
  · dsimp only [z,transportEnergy]
    simp only [mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      hx _ X pX rX,hx _ Y pY rY,hx _ A.body A.poly (.refl _)]
    rw [afVolume_comm Y X,afVolume_comm A.body X,afVolume_comm A.body Y]
    linear_combination -a*mul

end FacetMatrix.SimpleFacetChart
end AFEquality
