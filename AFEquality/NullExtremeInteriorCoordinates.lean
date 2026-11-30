/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ParabolicTilt

/-! Coordinates for a local chart of straight chords. The third coordinate
is the height, and the label is the intercept at height zero. -/

noncomputable section
namespace AFEquality.NullExtremeInterior
open Set Metric Parabolic
open scoped Topology

def atHeight (y : Space 2) (s : ℝ) : Space 3 := xyz (y 0) (y 1) s

def horizontal (x : Space 3) : Space 2 := WithLp.toLp 2 ![x 0,x 1]

def chartPoint (w : Space 2 → Space 2) (y : Space 2) (s : ℝ) : Space 3 :=
  atHeight (y+s • w y) s

@[simp] theorem height_atHeight (y : Space 2) (s : ℝ) : atHeight y s 2 = s := xyz_third ..
@[simp] theorem horizontal_atHeight (y : Space 2) (s : ℝ) : horizontal (atHeight y s) = y := by
  ext j
  fin_cases j <;> simp [atHeight,horizontal]

@[simp] theorem atHeight_horizontal (x : Space 3) : atHeight (horizontal x) (x 2) = x := by
  ext j
  fin_cases j <;> simp [horizontal,atHeight]

theorem atHeight_add (y z : Space 2) (s t : ℝ) : atHeight (y+z) (s+t) = atHeight y s+atHeight z t := by
  ext k; fin_cases k <;> simp [atHeight]

theorem atHeight_smul (a : ℝ) (y : Space 2) (s : ℝ) : atHeight (a • y) (a*s) = a • atHeight y s := by
  ext k; fin_cases k <;> simp [atHeight]

theorem chartPoint_eq_line (w : Space 2 → Space 2) (y : Space 2) (s : ℝ) :
    chartPoint w y s = atHeight y 0 + s • atHeight (w y) 1 := by
  rw [← atHeight_smul,← atHeight_add]; simp [chartPoint]

@[fun_prop] theorem continuous_atHeight : Continuous fun p : Space 2 × ℝ => atHeight p.1 p.2 := by
  unfold atHeight xyz; fun_prop
@[fun_prop] theorem continuous_horizontal : Continuous horizontal := by
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro j
  fin_cases j <;> exact PiLp.continuous_apply 2 _ _

/-- Project a spatial vector along the chord of slope w onto the
horizontal coordinate plane. -/
def project (w : Space 2) (v : Space 3) : Space 2 := horizontal v - v 2 • w

theorem project_eq_zero_iff (w : Space 2) (v : Space 3) :
    project w v = 0 ↔ v = v 2 • atHeight w 1 := by
  constructor
  · intro h
    have eq := sub_eq_zero.mp h
    calc v = atHeight (horizontal v) (v 2) := (atHeight_horizontal _).symm
         _ = v 2 • atHeight w 1 := by rw [eq,← atHeight_smul,mul_one]
  · intro h
    have q := congrArg horizontal h
    rw [← atHeight_smul,horizontal_atHeight] at q
    exact sub_eq_zero.mpr q

end AFEquality.NullExtremeInterior
