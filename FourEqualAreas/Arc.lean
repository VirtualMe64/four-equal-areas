import FourEqualAreas.Candidate

/-! The upper half of the lower-left cap consists of the vertical intervals
[x, height x] for 0 ≤ x ≤ tip. We integrate this actual cross-section. -/

noncomputable section
open MeasureTheory Real Set

namespace FourEqualAreas

def ordinate (x : ℝ) : ℝ := √(radius^2 - x^2)
def height (x : ℝ) : ℝ := ordinate x - offset

theorem ordinate_continuous : Continuous ordinate :=
  Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))

theorem height_continuous : Continuous height := ordinate_continuous.sub continuous_const

theorem tip_small : 2 * tip < 1 := by
  have h : 0 < 1 - 2 * tip := pos_of_mul_pos_right gap_pos (Real.sqrt_nonneg 2)
  linarith only [h]

theorem height_lt_one (x : ℝ) : height x < 1 := by
  have h : ordinate x ≤ radius := by
    apply (Real.sqrt_le_left radius_pos.le).mpr
    exact sub_le_self _ (sq_nonneg x)
  have hr : radius < 2 := by
    unfold radius
    apply (div_lt_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr v_pos))).mpr
    linarith only [sqrt_v_bounds.1]
  have hc : 1 / 2 < c := by unfold c; linarith only [sqrt_two_bounds.1]
  unfold height offset
  nlinarith only [hr, h, mul_lt_mul_of_pos_left hc radius_pos]

theorem le_height {x : ℝ} (hx : x ∈ Icc 0 tip) : x ≤ height x := by
  have ho := offset_pos
  unfold height ordinate
  apply le_sub_iff_add_le.mpr
  apply Real.le_sqrt_of_sq_le
  nlinarith only [tip_on_arcs, pow_le_pow_left₀ hx.1 hx.2 2, mul_le_mul_of_nonneg_right hx.2 ho.le]

theorem cap_vertical {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    inCap x y ↔ x ∈ Icc 0 tip ∧ y ∈ Icc x (height x) := by
  have ho := offset_pos
  constructor
  · intro h
    refine ⟨⟨hx, by linarith only [cap_reach h, hxy]⟩, hxy, ?_⟩
    apply le_sub_iff_add_le.mpr
    apply Real.le_sqrt_of_sq_le
    linarith only [h.2]
  · rintro ⟨_, _, hy⟩
    have h : y + offset ≤ √(radius^2 - x^2) := le_sub_iff_add_le.mp hy
    have hp : 0 < y + offset := by linarith only [ho, hx, hxy]
    have hn : 0 ≤ radius^2 - x^2 := by
      by_contra! hneg
      rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at h
      exact hp.not_ge h
    have hs := pow_le_pow_left₀ hp.le h 2
    rw [Real.sq_sqrt hn] at hs
    constructor
    · nlinarith only [hs, mul_le_mul_of_nonneg_right hxy ho.le]
    · linarith only [hs]

theorem ordinate_integral :
    (∫ x in (0:ℝ)..tip, ordinate x) = radius^2 * ((cos α * sin α + α) / 2) := by
  have hu := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := α)
    (f := fun θ => radius * sin θ) (f' := fun θ => radius * cos θ)
    (fun θ _ => (Real.hasDerivAt_sin θ).const_mul radius)
    (continuous_const.mul continuous_cos).continuousOn ordinate_continuous
  simp only [sin_zero, mul_zero] at hu
  unfold tip
  rw [← hu]
  have he : EqOn (fun θ => (ordinate ∘ (fun t => radius * sin t)) θ * (radius * cos θ))
      (fun θ => radius^2 * cos θ ^ 2) (uIcc 0 α) := by
    intro θ hθ
    rw [uIcc_of_le (by unfold α; positivity : 0 ≤ α)] at hθ
    have hc : 0 ≤ cos θ := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith only [hθ.1, pi_pos], by unfold α at hθ; linarith only [hθ.2, pi_pos]⟩
    have hsq : radius^2 - (radius * sin θ)^2 = (radius * cos θ)^2 := by
      linear_combination -radius^2 * Real.sin_sq_add_cos_sq θ
    simp only [Function.comp_apply, ordinate, hsq, Real.sqrt_sq (mul_nonneg radius_pos.le hc)]
    ring
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const_mul, integral_cos_sq]
  simp

theorem half_cap_integral :
    (∫ x in (0:ℝ)..tip, height x - x) = 1 / 8 := by
  rw [intervalIntegral.integral_sub (g := fun x : ℝ => x) (height_continuous.intervalIntegrable _ _)
        (continuous_id.intervalIntegrable _ _), integral_id]
  unfold height
  rw [intervalIntegral.integral_sub (ordinate_continuous.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), ordinate_integral, intervalIntegral.integral_const]
  simp only [smul_eq_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hc : cos α = c + sin α := sub_eq_iff_eq_add.mp cos_sub_sin
  rw [hc]
  unfold tip offset
  calc
    _ = radius^2 * (α - c * sin α) / 2 := by ring
    _ = 1 / 8 := by rw [v_formula, scaled_area]; norm_num

end FourEqualAreas
