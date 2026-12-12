import FourEqualAreas.SupportProjection

/-! Integrating the larger of the two coordinate projections recovers
the length of an edge. The switching angle is allowed to be an endpoint. -/
noncomputable section
open Set Real
namespace FourEqualAreas

theorem abs_pair (a b : ℝ) : |a+b| + |a-b| = 2 * max |a| |b| := by
  simp only [abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

def angular (x y θ : ℝ) := max (x*cos θ) (y*sin θ)

theorem angular_cont (x y : ℝ) : Continuous (angular x y) := by
  unfold angular
  fun_prop

theorem quarter_angle {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 < r) (he : x^2+y^2 = r^2) :
    ∃ t ∈ Icc (0:ℝ) (π/2), r*sin t = x ∧ r*cos t = y := by
  have hl := div_nonneg hx hr.le
  have hh : x / r ≤ 1 := (div_le_one hr).mpr (by nlinarith [sq_nonneg y])
  let t := arcsin (x/r)
  have ht : t ∈ Icc (0:ℝ) (π/2) := ⟨arcsin_nonneg.mpr hl,arcsin_le_pi_div_two _⟩
  have hs : r*sin t = x := by
    rw [show sin t = x/r from sin_arcsin (by linarith) hh,mul_div_cancel₀ _ hr.ne']
  refine ⟨t,ht,hs,?_⟩
  have hc : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1,pi_pos],ht.2⟩
  have hq : (r*cos t)^2 = y^2 := by
    have h := congrArg (fun z => z^2) hs
    dsimp at h
    rw [mul_pow] at h ⊢
    nlinarith only [h,he,congrArg (fun z => r^2*z) (sin_sq_add_cos_sq t)]
  exact (sq_eq_sq₀ (mul_nonneg hr.le hc) hy).mp hq

theorem angular_integral {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 < r) (he : x^2+y^2 = r^2) :
    (∫ θ in (0:ℝ)..π/2, angular x y θ) = r := by
  obtain ⟨t,ht,hs,hc⟩ := quarter_angle hx hy hr he
  have hh : x * cos t = y * sin t := by rw [← hs,← hc]; ring
  have hl : EqOn (angular x y) (fun θ => x*cos θ) (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    intro θ h
    have h₁ := sin_le_sin_of_le_of_le_pi_div_two (by linarith [h.1,pi_pos]) ht.2 h.2
    have h₂ := cos_le_cos_of_nonneg_of_le_pi h.1 (by linarith [ht.2,pi_pos]) h.2
    exact max_eq_left ((mul_le_mul_of_nonneg_left h₁ hy).trans
      (hh.ge.trans (mul_le_mul_of_nonneg_left h₂ hx)))
  have hu : EqOn (angular x y) (fun θ => y*sin θ) (uIcc t (π/2)) := by
    rw [uIcc_of_le ht.2]
    intro θ h
    have h₁ := sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1,pi_pos]) h.2 h.1
    have h₂ := cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith [h.2,pi_pos]) h.1
    exact max_eq_right ((mul_le_mul_of_nonneg_left h₂ hx).trans
      (hh.le.trans (mul_le_mul_of_nonneg_left h₁ hy)))
  have hi := angular_cont x y
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable 0 t)
    (hi.intervalIntegrable t (π/2)),intervalIntegral.integral_congr hl,intervalIntegral.integral_congr hu,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_cos,integral_sin,
    sin_zero,cos_pi_div_two,sub_zero,sub_zero,← hs,← hc]
  linear_combination r * sin_sq_add_cos_sq t

theorem StraightEdge.angle (L : StraightEdge) :
    (∫ θ in (0:ℝ)..π/2, angular |L.dst 0-L.src 0| |L.dst 1-L.src 1| θ) = L.len := by
  apply angular_integral (abs_nonneg _) (abs_nonneg _) L.length_pos
  have hd : dist L.dst L.src = L.len := by
    rw [dst,src,L.axis_isometry.dist_eq,Real.dist_eq,sub_zero,abs_of_pos L.length_pos]
  rw [← hd,PiLp.dist_eq_of_L2,Fin.sum_univ_two,Real.dist_eq,Real.dist_eq,Real.sq_sqrt (by positivity)]

end FourEqualAreas
