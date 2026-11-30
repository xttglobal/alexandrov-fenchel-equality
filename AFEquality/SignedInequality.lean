/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.OrdinaryInequality
import AFEquality.EqualityCriterion

/-! Alexandrov–Fenchel on differences of support functions.
Comparison against an arbitrary body is obtained by polarizing the ordinary
inequality on two Minkowski perturbations and taking a one-sided limit. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace AFEquality

private theorem af_perturb_both {m : ℕ} (C : Fin m → Body (m+2)) (L P Q : Body (m+2))
    {s : ℝ} (hs : 0 ≤ s) :
    afVolume (L+s • P) (L+s • Q) C = afVolume L L C +
      s*(afVolume P L C + afVolume Q L C) + s^2*afVolume P Q C := by
  have right (Y : Body (m+2)) : afVolume Y (L+s • Q) C =
      afVolume L Y C + s*afVolume Q Y C := by
    rw [afVolume_comm Y,afVolume_perturb (mixedAreaMeasure_represents _) L Q hs]
  rw [afVolume_perturb (mixedAreaMeasure_represents _) L P hs,right L,right P,
    afVolume_comm L P,afVolume_comm Q P]
  ring

/-- Ordinary AF with a signed first argument, for every comparison body and
all compact convex references. -/
theorem signed_alexandrov_fenchel {m : ℕ} (C : Fin m → Body (m+2)) (P Q L : Body (m+2)) :
    (afVolume P P C - 2*afVolume P Q C + afVolume Q Q C)*afVolume L L C ≤
      (afVolume P L C - afVolume Q L C)^2 := by
  let a := afVolume L L C
  let b := afVolume P L C
  let c := afVolume Q L C
  let d := afVolume P P C
  let e := afVolume P Q C
  let f := afVolume Q Q C
  let F (s : ℝ) := (d-2*e+f)*(a+2*s*c+s^2*f)
  let G (s : ℝ) := (b-c+s*(e-f))^2
  have continuousF : Continuous F := by dsimp [F]; fun_prop
  have continuousG : Continuous G := by dsimp [G]; fun_prop
  have target : F 0 ≤ G 0 := by
    apply le_of_tendsto_of_tendsto
      (continuousF.continuousAt (x := 0)).continuousWithinAt.tendsto
      (continuousG.continuousAt (x := 0)).continuousWithinAt.tendsto
      (b := 𝓝[>] (0:ℝ))
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with s hs
    have af := alexandrov_fenchel m (L+s • P) (L+s • Q) C
    rw [af_perturb_both C L P P hs.le,af_perturb_both C L Q Q hs.le,
      af_perturb_both C L P Q hs.le] at af
    change (a+s*(b+b)+s^2*d)*(a+s*(c+c)+s^2*f) ≤ (a+s*(b+c)+s^2*e)^2 at af
    have factor : s^2*(F s-G s) =
        (a+s*(b+b)+s^2*d)*(a+s*(c+c)+s^2*f) - (a+s*(b+c)+s^2*e)^2 := by
      dsimp [F,G]
      ring
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (factor.trans_le (sub_nonpos.mpr af)) (sq_pos_of_pos hs))
  simpa only [F,G,zero_mul,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] using target

private theorem linear_le_zero_of_small {a b : ℝ} (h : ∀ s : ℝ, 0 < s → a ≤ s*b) : a ≤ 0 := by
  have limit : Tendsto (fun s : ℝ => s*b) (𝓝[>] 0) (𝓝 0) := by
    have cont : Continuous (fun s : ℝ => s*b) := by fun_prop
    have atZero : ContinuousWithinAt (fun s : ℝ => s*b) (Ioi 0) 0 := cont.continuousWithinAt
    simpa only [zero_mul] using atZero.tendsto
  apply le_of_tendsto_of_tendsto tendsto_const_nhds limit
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with s hs
  exact h s hs

private theorem primitive_zero_pairing_le {m : ℕ} (C : Fin m → Body (m+2)) (P Q L T : Body (m+2))
    (pos : 0 < afVolume L L C) (primitive : afVolume P L C = afVolume Q L C)
    (null : afVolume P P C - 2*afVolume P Q C + afVolume Q Q C = 0) :
    afVolume T P C ≤ afVolume T Q C := by
  have coeff : 2*(afVolume T P C-afVolume T Q C)*afVolume L L C ≤ 0 := by
    apply linear_le_zero_of_small (b := (afVolume T L C)^2-afVolume T T C*afVolume L L C)
    intro s hs
    have af := signed_alexandrov_fenchel C (P+s • T) Q L
    rw [af_perturb_both C P T T hs.le,afVolume_perturb (mixedAreaMeasure_represents _) P T hs.le,
      afVolume_perturb (mixedAreaMeasure_represents _) P T hs.le,primitive] at af
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_right (a := s) _ hs
    have base : (afVolume P P C - 2*afVolume P Q C + afVolume Q Q C)*afVolume L L C = 0 := by
      rw [null,zero_mul]
    nlinarith only [af,base]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right
    (nonpos_of_mul_nonpos_left coeff pos) (by norm_num : (0:ℝ) < 2))

/-- On the primitive hyperplane the signed mixed-volume form is nonpositive.
Its null vectors are exactly the differences with zero free-slot area
measure. The reference body need only have positive self-pairing. -/
theorem primitive_signed_form_and_kernel {m : ℕ} (C : Fin m → Body (m+2)) (P Q L : Body (m+2))
    (pos : 0 < afVolume L L C) (primitive : afVolume P L C = afVolume Q L C) :
    afVolume P P C - 2*afVolume P Q C + afVolume Q Q C ≤ 0 ∧
      (afVolume P P C - 2*afVolume P Q C + afVolume Q Q C = 0 ↔
        (mixedAreaMeasure (Fin.cons P C)).toMeasure = (mixedAreaMeasure (Fin.cons Q C)).toMeasure) := by
  have af := signed_alexandrov_fenchel C P Q L
  rw [primitive,sub_self,zero_pow (by decide : 2 ≠ 0)] at af
  refine ⟨nonpos_of_mul_nonpos_left af pos,?_,?_⟩
  · intro null
    apply measure_ext_support
    intro T
    have rev : afVolume Q Q C - 2*afVolume Q P C + afVolume P P C = 0 := by
      rw [afVolume_comm Q P]
      linarith only [null]
    have eq := le_antisymm (primitive_zero_pairing_le C P Q L T pos primitive null)
      (primitive_zero_pairing_le C Q P L T pos primitive.symm rev)
    rw [(mixedAreaMeasure_represents _).2 T,(mixedAreaMeasure_represents _).2 T]
    exact congrArg (fun a : ℝ => ((m+2:ℕ):ℝ)*a) eq
  · intro eq
    have test (T : Body (m+2)) : afVolume T P C = afVolume T Q C := by
      have same := (mixedAreaMeasure_represents (Fin.cons P C)).2 T
      rw [eq,(mixedAreaMeasure_represents _).2 T] at same
      exact (mul_left_cancel₀ (by positivity : ((m+2:ℕ):ℝ) ≠ 0) same).symm
    rw [test P,← test Q,afVolume_comm Q P]
    ring

end AFEquality
