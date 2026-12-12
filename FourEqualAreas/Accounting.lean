import FourEqualAreas.Components
import FourEqualAreas.Corner

/-! Quantitative cost of merging the smaller components into four connected
cells. B is twice the original length of the internal interfaces. -/

noncomputable section
open Real Finset

namespace FourEqualAreas.Lower

/-- Contact lengths from each group of smaller components to the four cores.
The length b counts edges between smaller components once. -/
structure Contacts where
  n : ℕ
  share : Fin n → Fin 4 → ℝ
  chosen : Fin n → Fin 4
  maximal : ∀ j i, share j i ≤ share j (chosen j)
  nonneg : ∀ j i, 0 ≤ share j i
  b : ℝ
  b_nonneg : 0 ≤ b

namespace Contacts

def q (D : Contacts) := ∑ j, ∑ i, D.share j i
def removed (D : Contacts) := D.b + ∑ j, D.share j (D.chosen j)

theorem savings (D : Contacts) : D.q + 2*D.b ≤ 4*D.removed := by
  have h : D.q ≤ 4 * ∑ j, D.share j (D.chosen j) := by
    rw [q, mul_sum]
    apply sum_le_sum
    intro j _
    simpa [sum_const, nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => D.maximal j i)
  unfold removed
  linarith only [D.b_nonneg, h]

end Contacts

def fee (a : ℝ) := √π/2 * √(1/4-a)

theorem fee_nonneg (a : ℝ) : 0 ≤ fee a := by unfold fee; positivity

theorem charge_le (C : Fin 4 → Color) (D : Contacts) (p : Fin 4 → ℝ) {B : ℝ}
    (hiso : √π * (∑ i, (C i).others) ≤ D.q + 2*D.b)
    (hremoved : ∑ i, p i + 2*D.removed ≤ B) :
    (∑ i, (p i + fee (C i).a)) ≤ B := by
  have h : (∑ i, fee (C i).a) ≤ √π/2 * (∑ i, (C i).others) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (C i).deficit_bound (by positivity)
  rw [sum_add_distrib]
  linarith only [h, hiso, hremoved, D.savings]

/-- With u = √a, the identity 1/4-a = (1/2-u)(1/2+u) gives a uniform
linear lower bound for the square root of the discarded area. -/
theorem deficit_linear {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1/4) (hl : 0.342 ≤ √a) :
    2.3 * (1/2 - √a) ≤ √(1/4 - a) := by
  have hs : √a ≤ 1/2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hu]⟩
  have he : 2.3^2 * (1/2 - √a) ≤ 1/2 + √a := by linarith only [hl]
  apply Real.le_sqrt_of_sq_le
  nlinarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hs), Real.sq_sqrt ha]

theorem fee_floor {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1/4) (hl : 0.342 ≤ √a) :
    √π * (1/2 - √a) ≤ fee a := by
  have hs : √a ≤ 1/2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hu]⟩
  have he : 2 * (1/2 - √a) ≤ √(1/4 - a) := by
    linarith only [deficit_linear ha hu hl, hs]
  unfold fee
  linarith only [mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg π)]

theorem charge_floor {a p : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1/4) (hl : 0.342 ≤ √a)
    (hp : √π * √a ≤ p) : √π/2 ≤ p + fee a := by
  linarith only [hp, fee_floor ha hu hl]

theorem one_side_floor {a p : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1/4) (hl : 0.342 ≤ √a)
    (hp : √(2*π*a) ≤ p) : 1.1793 ≤ p + fee a := by
  have he : 1.4142 ≤ √2 := by linarith only [sqrt_two_bounds.1]
  have h : 0.665355 ≤ √2 * √a + √(1/4-a)/2 := by
    linarith only [mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg a), hl, deficit_linear ha hu hl]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)] at hp
  unfold fee
  linarith only [mul_le_mul sqrt_pi_lower.le h (by norm_num) (Real.sqrt_nonneg π), hp]

theorem doubled_floor {a p : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1/4) (hl : 0.342 ≤ √a)
    (hp : 2 * (√π * √a) ≤ p) : 1.534 ≤ p + fee a := by
  have h : 0.8657 ≤ 2*√a + √(1/4-a)/2 := by linarith only [hl, deficit_linear ha hu hl]
  unfold fee
  linarith only [mul_le_mul sqrt_pi_lower.le h (by norm_num) (Real.sqrt_nonneg π), hp]

theorem corner_floor {a p : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1/4) (hl : 0.342 ≤ √a)
    {P Q : Corner.Chain} (h : Corner.Pair P Q) (harea : a ≤ P.area + Q.area)
    (hper : P.len + Q.len ≤ p) : √v ≤ p - Corner.reach P + fee a / 2 := by
  have hq := Corner.corner_inequality h ha harea
  rw [Real.sqrt_mul v_pos.le] at hq
  have hs : √a ≤ 1/2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hu]⟩
  have he := mul_le_mul_of_nonneg_right compensation.le (sub_nonneg.mpr hs)
  linarith only [hper, he, hq, fee_floor ha hu hl]

end FourEqualAreas.Lower
