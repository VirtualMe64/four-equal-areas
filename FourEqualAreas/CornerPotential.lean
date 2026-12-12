import FourEqualAreas.Arc

/-! A direct route to the corner estimate. After rescaling, the farthest
vertex (x,y) has x + y = 2 tip. On the entire range of both coordinates,
the function t ↦ √(radius² - t²) + t is increasing. Its primitive is
therefore minimized at the symmetric pair when the sum is fixed. -/

noncomputable section
open Real Set MeasureTheory

namespace FourEqualAreas.Corner

def G (x : ℝ) := ∫ t in (0:ℝ)..x, ordinate t

theorem radius_large : 3/2 < radius := by
  unfold radius
  apply (lt_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr v_pos))).mpr
  linarith only [sqrt_v_bounds.2]

theorem ordinate_sq {t : ℝ} (ht : t ∈ Icc 0 (2 * tip)) :
    ordinate t ^ 2 + t ^ 2 = radius ^ 2 := by
  have h : t ≤ radius := by linarith only [ht.2, tip_small, radius_large]
  unfold ordinate
  rw [Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ ht.1 h 2)), sub_add_cancel]

theorem below_ordinate {t : ℝ} (h : t ∈ Icc 0 (2 * tip)) : t ≤ ordinate t := by
  apply Real.le_sqrt_of_sq_le
  have ht : t ≤ 1 := h.2.trans tip_small.le
  nlinarith only [pow_le_pow_left₀ h.1 ht 2, pow_le_pow_left₀ (by norm_num) radius_large.le 2]

theorem plus_mono : MonotoneOn (fun t => ordinate t + t) (Icc 0 (2 * tip)) := by
  intro x hx y hy hxy
  change ordinate x + x ≤ ordinate y + y
  apply le_of_mul_le_mul_right _ (show 0 < ordinate x + ordinate y by
    have hp : 0 < ordinate x := by
      apply Real.sqrt_pos.mpr
      nlinarith only [pow_le_pow_left₀ hx.1 (hx.2.trans tip_small.le) 2,
        pow_le_pow_left₀ (by norm_num) radius_large.le 2]
    exact add_pos_of_pos_of_nonneg hp (Real.sqrt_nonneg _))
  nlinarith only [ordinate_sq hx, ordinate_sq hy,
    mul_le_mul_of_nonneg_left (add_le_add (below_ordinate hx) (below_ordinate hy))
      (sub_nonneg.mpr hxy)]

theorem G_diff (a b : ℝ) : G b - G a = ∫ t in a..b, ordinate t := by
  rw [sub_eq_iff_eq_add', G, G, intervalIntegral.integral_add_adjacent_intervals
    (ordinate_continuous.intervalIntegrable _ _) (ordinate_continuous.intervalIntegrable _ _)]

theorem plus_integral (a b : ℝ) :
    (∫ t in a..b, ordinate t + t) = G b - G a + (b^2 - a^2)/2 := by
  rw [intervalIntegral.integral_add (g := fun t : ℝ => t) (ordinate_continuous.intervalIntegrable _ _)
    (continuous_id.intervalIntegrable _ _), integral_id, G_diff]

theorem support_line {x : ℝ} (hx : x ∈ Icc 0 (2 * tip)) :
    (x - tip) * (ordinate tip + tip) ≤ G x - G tip + (x^2 - tip^2)/2 := by
  have ht : tip ∈ Icc 0 (2 * tip) := ⟨tip_pos.le, by linarith only [tip_pos]⟩
  have hc : Continuous (fun t => ordinate t + t) := ordinate_continuous.add continuous_id
  rcases le_total tip x with h | h
  · have he : (∫ _ in tip..x, ordinate tip + tip) ≤ ∫ t in tip..x, ordinate t + t :=
      intervalIntegral.integral_mono_on h (continuous_const.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _) fun t hh =>
          plus_mono ht ⟨ht.1.trans hh.1, hh.2.trans hx.2⟩ hh.1
    rwa [intervalIntegral.integral_const, smul_eq_mul, plus_integral] at he
  · have he : (∫ t in x..tip, ordinate t + t) ≤ ∫ _ in x..tip, ordinate tip + tip :=
      intervalIntegral.integral_mono_on h (hc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun t hh =>
          plus_mono ⟨hx.1.trans hh.1, hh.2.trans ht.2⟩ ht hh.2
    rw [intervalIntegral.integral_const, smul_eq_mul, plus_integral] at he
    linarith only [he]

theorem G_tip : 2 * G tip - tip^2 - 2 * offset * tip = 1/4 := by
  have h := half_cap_integral
  rw [intervalIntegral.integral_sub (g := fun t : ℝ => t) (height_continuous.intervalIntegrable _ _)
    (continuous_id.intervalIntegrable _ _), integral_id] at h
  unfold height at h
  rw [intervalIntegral.integral_sub (ordinate_continuous.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul] at h
  unfold G
  linarith only [h]

theorem tip_minimum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y = 2*tip) :
    1/4 + offset * (x+y) + x*y ≤ G x + G y := by
  have h₁ := support_line (x := x) ⟨hx, by linarith only [hs, hy]⟩
  have h₂ := support_line (x := y) ⟨hy, by linarith only [hs, hx]⟩
  have ht := congrArg (fun z => z * (ordinate tip + tip)) hs
  have hu := congrArg (fun z => z ^ 2) hs
  rw [hs]
  dsimp only at ht hu
  linarith only [h₁, h₂, G_tip, ht, hu]

end FourEqualAreas.Corner
