import FourEqualAreas.Corner

/-! A polygonal isoperimetric estimate. A path can be split at horizontal
extrema. Each traversal from the center line to an extreme contributes a
quarter disk to the integrated inequality, irrespective of backtracking. -/

noncomputable section
open Real Set MeasureTheory Finset

namespace FourEqualAreas.Corner

theorem G_radius : G radius = radius^2 * π / 4 := by
  have hu := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π/2)
    (f := fun θ => radius * sin θ) (f' := fun θ => radius * cos θ)
    (fun θ _ => (Real.hasDerivAt_sin θ).const_mul radius)
    (continuous_const.mul continuous_cos).continuousOn ordinate_continuous
  simp only [sin_zero, mul_zero, sin_pi_div_two, mul_one] at hu
  rw [G, ← hu]
  have he : EqOn (fun θ => (ordinate ∘ (fun t => radius * sin t)) θ * (radius * cos θ))
      (fun θ => radius^2 * cos θ ^ 2) (uIcc 0 (π/2)) := by
    intro θ hθ
    rw [uIcc_of_le (by positivity : 0 ≤ π/2)] at hθ
    have hc := Real.cos_nonneg_of_mem_Icc (x := θ)
      ⟨by linarith only [hθ.1, pi_pos], hθ.2⟩
    have hsq : radius^2 - (radius * sin θ)^2 = (radius * cos θ)^2 := by
      linear_combination -radius^2 * Real.sin_sq_add_cos_sq θ
    simp only [Function.comp_apply, ordinate, hsq, Real.sqrt_sq (mul_nonneg radius_pos.le hc)]
    ring
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const_mul, integral_cos_sq]
  simp
  ring

theorem G_neg (y : ℝ) : G (-y) = -G y := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := y) ordinate
  simp only [ordinate, neg_sq, neg_zero] at h
  unfold G ordinate
  rw [intervalIntegral.integral_symm, ← h]

/-- The integral of -y dx along one segment. -/
def strip (p q : Point) : ℝ := -(p.2+q.2)/2 * (q.1-p.1)

theorem segment_abs {a b : ℝ} (ha : a ∈ Icc (-radius) radius)
    (hb : b ∈ Icc (-radius) radius) (u : ℝ) :
    |G b - G a| + |(a+b)/2 * u| ≤ radius * dist2 u (b-a) := by
  have h₁ := segment ha hb u
  have h₂ := segment ha hb (-u)
  have h₃ := segment hb ha u
  have h₄ := segment hb ha (-u)
  unfold dist2 at *
  rw [neg_sq] at h₂ h₄
  rw [sub_sq_comm a b] at h₃ h₄
  rw [abs_eq_max_neg, abs_eq_max_neg, ← max_add_add_left, max_le_iff]
  constructor <;> rw [← max_add_add_right, max_le_iff] <;> constructor <;>
    linarith only [h₁, h₂, h₃, h₄]

theorem edge_abs {k : ℝ} (hk : 0 < k) {p q : Point}
    (hp : k*p.2 ∈ Icc (-radius) radius) (hq : k*q.2 ∈ Icc (-radius) radius) :
    |G (k*q.2) - G (k*p.2)| + k^2 * |strip p q| ≤ radius * k * length p q := by
  have he := segment_abs hp hq (k*(q.1-p.1))
  have hd : dist2 (k*(q.1-p.1)) (k*q.2-k*p.2) = k * length p q := by
    unfold length dist2
    rw [← mul_sub, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]
  rw [hd, show (k*p.2+k*q.2)/2 * (k*(q.1-p.1)) = -(k^2 * strip p q) by unfold strip; ring,
    abs_neg, abs_mul, abs_of_nonneg (sq_nonneg k), ← mul_assoc] at he
  exact he

namespace Chain

def swept (P : Chain) := ∑ i ∈ range P.n, strip (P.vertex i) (P.vertex (i+1))

def within (P : Chain) (k : ℝ) :=
  ∀ i, i ≤ P.n → k*(P.vertex i).2 ∈ Icc (-radius) radius

theorem sweep_bound (P : Chain) {k : ℝ} (hk : 0 < k) (hi : P.within k) :
    |G (k*P.finish.2) - G (k*(P.vertex 0).2)| + k^2 * |P.swept| ≤ radius*k*P.len := by
  have ht := sum_range_sub (fun i => G (k*(P.vertex i).2)) P.n
  rw [finish, ← ht, swept, len, mul_sum]
  refine le_trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
    (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg k))) ?_
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i h
  have hl := mem_range.mp h
  exact edge_abs hk (hi i hl.le) (hi (i+1) hl)

end Chain
end FourEqualAreas.Corner
