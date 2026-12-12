import FourEqualAreas.Wing

/-! Exact area under the supporting lines chosen for one wing, by the
substitution y = (r/k) sin θ. The apex need not lie on the diagonal. -/
noncomputable section
open MeasureTheory Real Set
namespace FourEqualAreas.Corner

theorem wing_integral {H : ℝ → ℝ} (hc : Continuous H) {k q : ℝ}
    (hk : 0 < k) (hq : k*q ∈ Icc 0 (2*tip)) :
    k^2 * (∫ y in (0:ℝ)..q, wing H k y) =
      radius*k*(∫ θ in (0:ℝ)..turn k q, H θ) - G (k*q) + radius*k*q*cos (turn k q) := by
  let a := turn k q
  have ha : a ∈ Icc 0 (π/4) := turn_range hq
  have hs : radius*sin a = k*q := turn_sin hq
  have hu := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := a)
    (f := fun θ => (radius/k) * sin θ) (f' := fun θ => (radius/k) * cos θ)
    (fun θ _ => (hasDerivAt_sin θ).const_mul (radius/k))
    (continuous_const.mul continuous_cos).continuousOn (wing_cont hc k)
  have hend : radius/k*sin a = q := by rw [div_mul_eq_mul_div,hs,mul_div_cancel_left₀ _ hk.ne']
  simp only [sin_zero,mul_zero,hend] at hu
  have he : EqOn
      (fun θ => k^2 * ((wing H k ∘ fun t => radius/k*sin t) θ * (radius/k*cos θ)))
      (fun θ => radius*k*H θ - radius^2 * sin θ^2) (uIcc 0 a) := by
    intro t ht
    rw [uIcc_of_le ha.1] at ht
    have ht' : t ∈ Icc 0 (π/4) := ⟨ht.1,ht.2.trans ha.2⟩
    have ht'' : turn k (radius/k*sin t) = t := by
      rw [turn,← mul_assoc,mul_div_cancel₀ _ hk.ne',mul_div_cancel_left₀ _ radius_pos.ne',
        arcsin_sin (by linarith [ht'.1,pi_pos]) (by linarith [ht'.2,pi_pos])]
    have hw := wing_eq (H := H) (k := k) (y := radius/k*sin t) (by rw [ht'']; exact ht')
    rw [ht''] at hw
    simp only [Function.comp_apply]
    calc
      _ = radius*k*(wing H k (radius/k*sin t)*cos t) := by field_simp
      _ = _ := by rw [hw]; field_simp
  have hG := G_angle ha
  rw [hs] at hG
  rw [← hu,← intervalIntegral.integral_const_mul,intervalIntegral.integral_congr he,
    intervalIntegral.integral_sub ((continuous_const.mul hc).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_sin.pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_sin_sq,
    sin_zero,hG]
  change _ = radius*k*(∫ θ in (0:ℝ)..a, H θ) - _ + radius*k*q*cos a
  linear_combination radius * cos a * hs

end FourEqualAreas.Corner
