import FourEqualAreas.Boundary

/-! Both components of the normal flux use the same angular parameter.
The pointwise unit bound on the field gives the sharp length coefficient. -/

noncomputable section
open MeasureTheory Real Set

namespace FourEqualAreas

theorem alpha_pos : 0 < α := by unfold α; positivity

def arcPoint (θ : ℝ) : Plane := pt (radius * sin θ) (radius * cos θ - offset)

theorem arcPoint_continuous : Continuous arcPoint :=
  continuous_pt (continuous_const.mul continuous_sin)
    ((continuous_const.mul continuous_cos).sub continuous_const)

theorem arc_coords {θ : ℝ} (hθ : θ ∈ uIcc 0 α) :
    height (radius * sin θ) = radius * cos θ - offset ∧
    invHeight (radius * cos θ - offset) = radius * sin θ := by
  rw [uIcc_of_le alpha_pos.le] at hθ
  have hc : 0 ≤ cos θ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith only [hθ.1, pi_pos], by unfold α at hθ; linarith only [hθ.2, pi_pos]⟩
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
    (by unfold α at hθ; linarith only [hθ.2, pi_pos])
  have e : radius^2 - (radius * sin θ)^2 = (radius * cos θ)^2 := by
    linear_combination -radius^2 * Real.sin_sq_add_cos_sq θ
  have d : radius^2 - (radius * cos θ)^2 = (radius * sin θ)^2 := by linarith only [e]
  simp only [height, invHeight, ordinate, sub_add_cancel, e, d,
    Real.sqrt_sq (mul_nonneg radius_pos.le hc), Real.sqrt_sq (mul_nonneg radius_pos.le hs),
    and_self]

theorem arc_end : radius * cos α - offset = tip := by
  unfold offset tip
  rw [← cos_sub_sin]
  ring

namespace FluxField

theorem arc_vertical (F : FluxField) :
    (∫ x in (0:ℝ)..tip, F.w (pt x (height x))) =
    ∫ θ in (0:ℝ)..α, F.w (arcPoint θ) * (radius * cos θ) := by
  have hc : Continuous (fun x => F.w (pt x (height x))) :=
    F.cw.comp (continuous_pt continuous_id height_continuous)
  have hu := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := α)
    (f := fun θ => radius * sin θ) (f' := fun θ => radius * cos θ)
    (fun θ _ => (Real.hasDerivAt_sin θ).const_mul radius)
    (continuous_const.mul continuous_cos).continuousOn hc
  simp only [sin_zero, mul_zero] at hu
  rw [tip, ← hu]
  apply intervalIntegral.integral_congr
  intro θ hθ
  simp only [Function.comp_apply, (arc_coords hθ).1, arcPoint]

theorem arc_horizontal (F : FluxField) :
    (∫ x in tip..edge, F.u (pt (invHeight x) x)) =
    ∫ θ in (0:ℝ)..α, F.u (arcPoint θ) * (radius * sin θ) := by
  have hc : Continuous (fun x => F.u (pt (invHeight x) x)) :=
    F.cu.comp (continuous_pt invHeight_continuous continuous_id)
  have hu := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := α)
    (f := fun θ => radius * cos θ - offset) (f' := fun θ => radius * -sin θ)
    (fun θ _ => ((Real.hasDerivAt_cos θ).const_mul radius).sub_const offset)
    (continuous_const.mul continuous_sin.neg).continuousOn hc
  simp only [cos_zero, mul_one, arc_end] at hu
  rw [edge, intervalIntegral.integral_symm, ← hu, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro θ hθ
  simp only [Function.comp_apply, (arc_coords hθ).2, arcPoint, mul_neg, neg_neg]

theorem unit_dot (F : FluxField) (z : Plane) (θ : ℝ) :
    |F.w z * cos θ + F.u z * sin θ| ≤ 1 := by
  apply abs_le.mpr
  constructor
  · nlinarith only [F.unit z, Real.sin_sq_add_cos_sq θ, sq_nonneg (F.w z + cos θ),
      sq_nonneg (F.u z + sin θ)]
  · nlinarith only [F.unit z, Real.sin_sq_add_cos_sq θ, sq_nonneg (F.w z - cos θ),
      sq_nonneg (F.u z - sin θ)]

theorem arc_bound (F : FluxField) : |F.arc| ≤ radius * α := by
  have hw : Continuous (fun θ => F.w (arcPoint θ) * (radius * cos θ)) :=
    (F.cw.comp arcPoint_continuous).mul (continuous_const.mul continuous_cos)
  have hu : Continuous (fun θ => F.u (arcPoint θ) * (radius * sin θ)) :=
    (F.cu.comp arcPoint_continuous).mul (continuous_const.mul continuous_sin)
  rw [arc, arc_vertical, arc_horizontal, ← intervalIntegral.integral_add
    (hw.intervalIntegrable _ _) (hu.intervalIntegrable _ _), ← Real.norm_eq_abs]
  have he : radius * α = radius * |α - 0| := by rw [sub_zero, abs_of_pos alpha_pos]
  rw [he]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro θ _
  rw [Real.norm_eq_abs, show F.w (arcPoint θ) * (radius * cos θ) +
      F.u (arcPoint θ) * (radius * sin θ) =
      radius * (F.w (arcPoint θ) * cos θ + F.u (arcPoint θ) * sin θ) by ring,
    abs_mul, abs_of_pos radius_pos]
  exact mul_le_of_le_one_right radius_pos.le (F.unit_dot _ _)

theorem side_bound (F : FluxField) {a b : ℝ} (h : a ≤ b) : |F.side a b| ≤ b - a := by
  have hn (x : ℝ) : ‖F.u (pt 0 x)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith only [F.unit (pt 0 x), sq_nonneg (F.w (pt 0 x))]
  have e := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun x => F.u (pt 0 x)) (fun x _ => hn x)
  simpa only [side, Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr h)] using e

theorem diagonal_bound (F : FluxField) : |F.diagonal tip (1-tip)| ≤ gap := by
  have hn (z : Plane) : ‖F.u z - F.w z‖ ≤ √2 := by
    rw [Real.norm_eq_abs]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    nlinarith only [F.unit z, sq_nonneg (F.u z + F.w z)]
  have e := intervalIntegral.norm_integral_le_of_norm_le_const (a := tip) (b := 1-tip)
    (f := fun x => F.u (pt x x) - F.w (pt x x)) (fun x _ => hn _)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith only [tip_small] : 0 ≤ 1-tip-tip),
    show 1-tip-tip = 1-2*tip by ring] at e
  exact e

end FluxField
end FourEqualAreas
