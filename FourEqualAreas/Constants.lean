import FourEqualAreas.Problem
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact formulas for the shape on page 1. The integral below is the
one-variable expression from Green's formula. Identifying it with the
volume of a planar set is a separate geometric step. -/

noncomputable section
open Real

namespace FourEqualAreas

def α : ℝ := π / 12
def c : ℝ := √2 / 2
def radius : ℝ := 1 / (2 * √v)
def tip : ℝ := radius * sin α
def gap : ℝ := √2 * (1 - 2 * tip)
def cutLength : ℝ := 4 * radius * α + gap

theorem sqrt_two_bounds : 1.41421356237 < √2 ∧ √2 < 1.41421356238 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)⟩

theorem sqrt_three_bounds : 1.73205080756 < √3 ∧ √3 < 1.73205080757 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)⟩

theorem v_bounds : 0.07878668590 < v ∧ v < 0.07878668591 := by
  unfold v
  constructor <;> linarith only [sqrt_three_bounds.1, sqrt_three_bounds.2, pi_gt_d20, pi_lt_d20]

theorem v_pos : 0 < v := lt_trans (by norm_num) v_bounds.1

theorem sqrt_v_bounds : 0.28068965 < √v ∧ √v < 0.28068967 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt
    linarith only [v_bounds.1]
  · apply (Real.sqrt_lt v_pos.le (by norm_num)).2
    linarith only [v_bounds.2]

theorem target_bounds : 7.9511857 < target ∧ target < 7.9511859 := by
  unfold target
  constructor <;> linarith only [sqrt_two_bounds.1, sqrt_two_bounds.2,
    sqrt_v_bounds.1, sqrt_v_bounds.2]

theorem target_lt_eight : target < 8 := by linarith only [target_bounds.2]

theorem sqrt_pi_lower : 1.772453 < √π := by
  apply Real.lt_sqrt_of_sq_lt
  linarith only [pi_gt_d6]

theorem compensation : 4 * √v < √π := by linarith only [sqrt_v_bounds.2, sqrt_pi_lower]

theorem sin_alpha : sin α = √2 * (√3 - 1) / 4 := by
  rw [show α = π / 4 - π / 6 by unfold α; ring, sin_sub, sin_pi_div_four,
      cos_pi_div_six, cos_pi_div_four, sin_pi_div_six]
  ring

theorem cos_sub_sin : cos α - sin α = c := by
  rw [show α = π / 4 - π / 6 by unfold α; ring, sin_sub, cos_sub, sin_pi_div_four,
      cos_pi_div_six, cos_pi_div_four, sin_pi_div_six]
  unfold c
  ring

theorem v_formula : α - c * sin α = v := by
  rw [sin_alpha]
  unfold α c v
  linear_combination (-(√3 - 1) / 8) * Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)

theorem arc_area_integral : (∫ θ in (0 : ℝ)..α, 1 - c * cos θ) = v := by
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((continuous_const.mul continuous_cos).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_cos, sin_zero]
  simpa using v_formula

theorem radius_pos : 0 < radius := by
  unfold radius
  have := v_pos
  positivity

theorem scaled_area : radius ^ 2 * v = 1 / 4 := by
  unfold radius
  rw [div_pow, mul_pow, Real.sq_sqrt v_pos.le]
  have hv := v_pos.ne'
  field_simp
  ring

theorem tip_pos : 0 < tip := by
  unfold tip
  exact mul_pos radius_pos (sin_pos_of_pos_of_lt_pi (by unfold α; positivity)
    (by unfold α; linarith only [pi_pos]))

theorem gap_pos : 0 < gap := by
  have hs : sin α < √v := by
    rw [sin_alpha]
    have h := mul_lt_mul_of_pos_left (sub_lt_sub_right sqrt_three_bounds.2 1)
      (show 0 < √2 by positivity)
    linarith only [h, sqrt_two_bounds.2, sqrt_v_bounds.1]
  have htip : 2 * tip < 1 := by
    unfold tip radius
    have hp : 0 < √v := Real.sqrt_pos.2 v_pos
    field_simp
    linarith only [hs]
  exact mul_pos (by positivity) (sub_pos.mpr htip)

theorem length_formula : cutLength = √2 + 2 * √v := by
  calc
    cutLength = √2 + 4 * radius * (α - c * sin α) := by
      unfold cutLength gap tip c
      ring
    _ = √2 + 2 * √v := by
      rw [v_formula]
      unfold radius
      have hp : √v ≠ 0 := (Real.sqrt_pos.2 v_pos).ne'
      field_simp
      nlinarith only [Real.sq_sqrt v_pos.le]

theorem counted_length : 4 + 2 * cutLength = target := by
  rw [length_formula]
  unfold target
  ring

end FourEqualAreas
