import FourEqualAreas.CornerPotential

/-! Integrate the pointwise Cauchy inequality against the displacement of
a line segment. The area term is signed, allowing the segment to turn back. -/

noncomputable section
open Real Set MeasureTheory

namespace FourEqualAreas.Corner

def dist2 (u v : ℝ) := √(u^2 + v^2)

theorem on_circle {t : ℝ} (ht : t ∈ Icc (-radius) radius) :
    ordinate t ^ 2 + t ^ 2 = radius ^ 2 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ht) 2
  rw [sq_abs] at he
  unfold ordinate
  rw [Real.sq_sqrt (sub_nonneg.mpr he), sub_add_cancel]

theorem in_band {t : ℝ} (ht : t ∈ Icc 0 (2*tip)) : t ∈ Icc (-radius) radius :=
  ⟨by linarith only [ht.1, radius_pos], by linarith only [ht.2, tip_small, radius_large]⟩

theorem weighted_step {t : ℝ} (ht : t ∈ Icc (-radius) radius) (u v : ℝ) :
    ordinate t * v - t * u ≤ radius * dist2 u v := by
  have hd : dist2 u v ^ 2 = u^2 + v^2 := Real.sq_sqrt (by positivity)
  apply le_of_sq_le_sq _ (mul_nonneg radius_pos.le (Real.sqrt_nonneg _))
  unfold dist2 at hd
  rw [mul_pow, hd, ← on_circle ht]
  nlinarith only [sq_nonneg (ordinate t * u + t * v)]

def line (a b t : ℝ) : ℝ := a + t * (b-a)

theorem line_continuous (a b : ℝ) : Continuous (line a b) :=
  continuous_const.add (continuous_id.mul continuous_const)

theorem line_mem {a b t : ℝ} (ha : a ∈ Icc (-radius) radius) (hb : b ∈ Icc (-radius) radius)
    (ht : t ∈ Icc 0 1) : line a b t ∈ Icc (-radius) radius := by
  have ht' := sub_nonneg.mpr ht.2
  unfold line
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left ha.1 ht', mul_le_mul_of_nonneg_left hb.1 ht.1]
  · nlinarith only [mul_le_mul_of_nonneg_left ha.2 ht', mul_le_mul_of_nonneg_left hb.2 ht.1]

theorem line_integral (a b : ℝ) : (∫ t in (0:ℝ)..1, line a b t) = (a+b)/2 := by
  unfold line
  have hc : Continuous (fun t : ℝ => t * (b-a)) := continuous_id.mul continuous_const
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_mul_const, integral_id, smul_eq_mul]
  ring

theorem line_substitution (a b : ℝ) :
    (∫ t in (0:ℝ)..1, ordinate (line a b t) * (b-a)) = G b - G a := by
  have hu := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
    (f := line a b) (f' := fun _ => b-a)
    (fun t _ => by
      simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (b-a)).const_add a))
    continuous_const.continuousOn ordinate_continuous
  rw [G_diff]
  simpa only [Function.comp_apply, line, zero_mul, add_zero, one_mul, add_sub_cancel] using hu

theorem segment {a b : ℝ} (ha : a ∈ Icc (-radius) radius) (hb : b ∈ Icc (-radius) radius) (u : ℝ) :
    G b - G a - (a+b)/2 * u ≤ radius * dist2 u (b-a) := by
  have h₁ : Continuous (fun t => ordinate (line a b t) * (b-a)) :=
    (ordinate_continuous.comp (line_continuous a b)).mul continuous_const
  have h₂ : Continuous (fun t => line a b t * u) := (line_continuous a b).mul continuous_const
  have he : (∫ t in (0:ℝ)..1, ordinate (line a b t) * (b-a) - line a b t * u) ≤
      ∫ _ in (0:ℝ)..1, radius * dist2 u (b-a) :=
    intervalIntegral.integral_mono_on zero_le_one ((h₁.sub h₂).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun t ht => weighted_step (line_mem ha hb ht) _ _
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    line_substitution, intervalIntegral.integral_mul_const, line_integral,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at he
  exact he

abbrev Point := ℝ × ℝ

def length (p q : Point) := dist2 (q.1-p.1) (q.2-p.2)
def signed (p q : Point) := (p.1*q.2 - p.2*q.1)/2
def potential (k : ℝ) (p : Point) := G (k*p.2) - k^2 * (p.1*p.2)/2

theorem edge_bound {k : ℝ} (hk : 0 < k) {p q : Point}
    (hp : k*p.2 ∈ Icc 0 (2*tip)) (hq : k*q.2 ∈ Icc 0 (2*tip)) :
    potential k q - potential k p + k^2 * signed p q ≤ radius * k * length p q := by
  have he := segment (in_band hp) (in_band hq) (k*(q.1-p.1))
  have hd : dist2 (k*(q.1-p.1)) (k*q.2-k*p.2) = k * length p q := by
    unfold length dist2
    rw [← mul_sub, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]
  rw [hd] at he
  unfold potential signed
  linarith only [he]

end FourEqualAreas.Corner
