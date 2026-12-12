import FourEqualAreas.SupportIntegral

/-! Integrate the supporting half-planes on one side of a point of
greatest diagonal reach. The angle chosen for level y has sine ky/r. -/
noncomputable section
open Set Real MeasureTheory
namespace FourEqualAreas.Corner

def turn (k y : ℝ) := arcsin (k*y/radius)

theorem turn_range {k y : ℝ} (h : k*y ∈ Icc 0 (2*tip)) :
    turn k y ∈ Icc (0:ℝ) (π/4) := by
  refine ⟨arcsin_nonneg.mpr (div_nonneg h.1 radius_pos.le),?_⟩
  have hs : 2/3 ≤ √2/2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have ht : k*y/radius ≤ sin (π/4) := by
    rw [sin_pi_div_four]
    refine le_trans ?_ hs
    apply (div_le_iff₀ radius_pos).mpr
    linarith [h.2,tip_small,radius_large]
  have he := arcsin_le_arcsin ht
  rw [arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])] at he
  exact he

theorem turn_sin {k y : ℝ} (h : k*y ∈ Icc 0 (2*tip)) :
    radius*sin (turn k y) = k*y := by
  have h₁ : 0 ≤ k*y/radius := div_nonneg h.1 radius_pos.le
  have h₂ : k*y/radius ≤ 1 := (div_le_one radius_pos).mpr
    (by linarith [h.2,tip_small,radius_large])
  rw [turn,sin_arcsin (by linarith) h₂,mul_div_cancel₀ _ radius_pos.ne']

theorem cos_quarter {t : ℝ} (ht : t ∈ Icc 0 (π/4)) : 0 < cos t :=
  cos_pos_of_mem_Ioo ⟨by linarith [ht.1,pi_pos],by linarith [ht.2,pi_pos]⟩

/-- Clamping the denominator outside the relevant range gives a continuous
function on the whole real line. -/
def wing (H : ℝ → ℝ) (k y : ℝ) :=
  (H (turn k y) - y*sin (turn k y)) / max (cos (turn k y)) (cos (π/4))

theorem wing_cont {H : ℝ → ℝ} (hc : Continuous H) (k : ℝ) : Continuous (wing H k) := by
  have hh : Continuous (turn k) := continuous_arcsin.comp (by fun_prop)
  have hp : 0 < cos (π/4) := cos_quarter ⟨by positivity,le_rfl⟩
  exact ((hc.comp hh).sub (continuous_id.mul (continuous_sin.comp hh))).div
    ((continuous_cos.comp hh).max continuous_const) (fun _ => (hp.trans_le (le_max_right _ _)).ne')

theorem wing_eq {H : ℝ → ℝ} {k y : ℝ} (ht : turn k y ∈ Icc 0 (π/4)) :
    wing H k y * cos (turn k y) = H (turn k y) - y*sin (turn k y) := by
  rw [wing,max_eq_left (cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith [pi_pos]) ht.2),
    div_mul_cancel₀ _ (cos_quarter ht).ne']

theorem wing_upper {H : ℝ → ℝ} {k x y : ℝ} (hy : k*y ∈ Icc 0 (2*tip))
    (h : ∀ t ∈ Icc (0:ℝ) (π/2), x*cos t + y*sin t ≤ H t) : x ≤ wing H k y := by
  have ht := turn_range hy
  apply le_of_mul_le_mul_right _ (cos_quarter ht)
  rw [wing_eq ht]
  exact le_sub_iff_add_le.mpr (h _ ⟨ht.1,by linarith [ht.2,pi_pos]⟩)

theorem G_angle {a : ℝ} (ha : a ∈ Icc 0 (π/4)) :
    G (radius*sin a) = radius^2 * ((cos a*sin a + a)/2) := by
  have hu := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := a)
    (f := fun θ => radius * sin θ) (f' := fun θ => radius * cos θ)
    (fun θ _ => (Real.hasDerivAt_sin θ).const_mul radius)
    (continuous_const.mul continuous_cos).continuousOn ordinate_continuous
  simp only [sin_zero,mul_zero] at hu
  rw [G,← hu]
  have he : EqOn (fun θ => (ordinate ∘ (fun t => radius * sin t)) θ * (radius * cos θ))
      (fun θ => radius^2 * cos θ ^ 2) (uIcc 0 a) := by
    intro θ hθ
    rw [uIcc_of_le ha.1] at hθ
    have hc := cos_quarter (show θ ∈ Icc 0 (π/4) from ⟨hθ.1,hθ.2.trans ha.2⟩)
    have hsq : radius^2 - (radius * sin θ)^2 = (radius * cos θ)^2 := by
      linear_combination -radius^2 * Real.sin_sq_add_cos_sq θ
    simp only [Function.comp_apply,ordinate,hsq,Real.sqrt_sq (mul_pos radius_pos hc).le]
    ring
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const_mul,integral_cos_sq]
  simp

end FourEqualAreas.Corner
