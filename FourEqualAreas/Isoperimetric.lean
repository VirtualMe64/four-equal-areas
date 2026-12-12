import FourEqualAreas.Sweep

/-! Path versions of the plane, half-plane and quadrant isoperimetric
inequalities. Coordinates are centered vertically before forming the paths.
The bounds allow several disjoint paths and overlapping projections. -/

noncomputable section
open Real Finset

namespace FourEqualAreas.Corner

/-- Each complete traversal of a half of the strip counts once.
Unfinished paths are permitted, with count zero. -/
def traversals (a b m : ℝ) : Prop :=
  m = 0 ∨
  (m = 1 ∧ ((a = 0 ∧ |b| = radius) ∨ (|a| = radius ∧ b = 0))) ∨
  (m = 2 ∧ ((a = -radius ∧ b = radius) ∨ (a = radius ∧ b = -radius)))

theorem G_extreme {a : ℝ} (ha : |a| = radius) : |G a| = radius^2 * π / 4 := by
  rcases abs_choice a with he | he
  · rw [← he, ha, G_radius, abs_of_nonneg (by positivity)]
  · have hx : a = -radius := by linarith only [he, ha]
    rw [hx, G_neg, abs_neg, G_radius, abs_of_nonneg (by positivity)]

theorem traversals_bound {a b m : ℝ} (h : traversals a b m) :
    m * (radius^2 * π / 4) ≤ |G b - G a| := by
  have hz : G 0 = 0 := by simp [G]
  rcases h with rfl | ⟨rfl,⟨rfl,hb⟩|⟨ha,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · simp
  · rw [one_mul, hz, sub_zero, G_extreme hb]
  · rw [one_mul, hz, zero_sub, abs_neg, G_extreme ha]
  · rw [G_neg, G_radius]
    linarith only [le_abs_self (radius^2 * π / 4 - -(radius^2 * π / 4))]
  · rw [G_neg, G_radius]
    linarith only [neg_le_abs (-(radius^2 * π / 4) - radius^2 * π / 4)]

/-- A finite family of paths of total length at most p. The absolute values
of the integrals of -y dx cover area a. The common scale k puts the two
extreme levels at ±radius. Cuts through any intermediate vertices are allowed. -/
structure Sweep (m a p : ℝ) where
  n : ℕ
  path : Fin n → Chain
  k : ℝ
  pos : 0 < k
  inside : ∀ j, (path j).within k
  count : Fin n → ℝ
  runs : ∀ j, traversals (k*((path j).vertex 0).2) (k*(path j).finish.2) (count j)
  complete : m ≤ ∑ j, count j
  area : a ≤ ∑ j, |(path j).swept|
  perim : ∑ j, (path j).len ≤ p

namespace Sweep

variable {m a p : ℝ}

theorem integrated (S : Sweep m a p) :
    m * (radius^2 * π / 4) + S.k^2 * a ≤ radius*S.k*p := by
  have hn := mul_pos radius_pos S.pos
  refine (add_le_add (mul_le_mul_of_nonneg_right S.complete (by positivity))
    (mul_le_mul_of_nonneg_left S.area (sq_nonneg _))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left S.perim hn.le)
  rw [sum_mul, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  exact (add_le_add_right (traversals_bound (S.runs j)) _).trans
    ((S.path j).sweep_bound S.pos (S.inside j))

theorem isoperimetric (S : Sweep m a p) (hm : 0 ≤ m) (ha : 0 ≤ a) :
    √(m * π * a) ≤ p := by
  apply le_of_mul_le_mul_left _ (mul_pos radius_pos S.pos)
  refine le_trans ?_ S.integrated
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith only [sq_nonneg (m * (radius^2 * π / 4) - S.k^2 * a)]

theorem quadrant (S : Sweep 1 a p) (ha : 0 ≤ a) : √(π*a) ≤ p := by
  simpa using S.isoperimetric (by norm_num) ha

theorem half_plane (S : Sweep 2 a p) (ha : 0 ≤ a) : √(2*π*a) ≤ p :=
  S.isoperimetric (by norm_num) ha

theorem plane (S : Sweep 4 a p) (ha : 0 ≤ a) : 2 * (√π * √a) ≤ p := by
  have h := S.isoperimetric (by norm_num) ha
  rw [mul_assoc, Real.sqrt_mul (by norm_num), Real.sqrt_mul pi_pos.le,
    show √(4:ℝ) = 2 from (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)] at h
  exact h

end Sweep
end FourEqualAreas.Corner
