import FourEqualAreas.Network

/-! Consequences of the square isoperimetric profile for the merged cells
and the cuts separating a pair of cells. The profile itself is a hypothesis. -/

noncomputable section
open Finset Real

namespace FourEqualAreas.Lower

def profile (a : ℝ) := min 1 (min (√(π*a)) (√(π*(1-a))))

theorem profile_le {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1/4) :
    √π * √a ≤ profile a := by
  rw [← Real.sqrt_mul pi_pos.le]
  have he : π*a ≤ 1 := by
    have := mul_le_mul pi_le_four hu ha (by norm_num)
    linarith
  exact le_min (Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using he⟩)
    (le_min le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) pi_pos.le)))

theorem profile_floor {a x : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1/4)
    (hl : a ≤ x) (hr : a ≤ 1-x) : √π * √a ≤ profile x := by
  have h := (le_min_iff.mp (profile_le ha hu)).1
  rw [← Real.sqrt_mul pi_pos.le] at h ⊢
  exact le_min h (le_min (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hl pi_pos.le))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hr pi_pos.le)))

/-- Measurements of the merged cells, with the isoperimetric profile
applied to single cells and pairs. -/
structure Merged (C : Idx → Color) (N : Network) where
  area : Idx → ℝ
  contains : ∀ i, (C i).a ≤ area i
  full : ∑ i, area i = 1
  single : ∀ i, profile (area i) ≤ N.p i
  pair : ∀ i j, i ≠ j → profile (area i + area j) ≤ N.cut i j

def large (C : Idx → Color) := ∀ i, 0.342 < √(C i).a

namespace Merged

variable {C : Idx → Color} {N : Network}

theorem area_floor (M : Merged C N) (hc : large C) (i : Idx) : 0.116 ≤ M.area i := by
  have he := pow_le_pow_left₀ (by norm_num) (hc i).le 2
  rw [Real.sq_sqrt (C i).a_nonneg] at he
  linarith only [he, M.contains i]

theorem single_floor (M : Merged C N) (hc : large C) (i : Idx) : √π * √(C i).a ≤ N.p i := by
  have h := sum_except M.area (M.area_floor hc) i
  refine (profile_floor (C i).a_nonneg (C i).a_le (M.contains i) ?_).trans (M.single i)
  linarith only [h, M.full, (C i).a_le]

theorem pair_floor (M : Merged C N) (hc : large C) {i j : Idx} (hn : i ≠ j) :
    0.85 ≤ N.cut i j := by
  have h := sum_except_two M.area (M.area_floor hc) hn
  have hp : √π * √0.232 ≤ profile (M.area i + M.area j) :=
    profile_floor (by norm_num) (by norm_num)
      (by linarith only [M.area_floor hc i, M.area_floor hc j])
      (by linarith only [h, M.full])
  refine le_trans ?_ (hp.trans (M.pair i j hn))
  have hs : (0.48:ℝ) ≤ √0.232 := Real.le_sqrt_of_sq_le (by norm_num)
  have hu := mul_le_mul sqrt_pi_lower.le hs (by norm_num) (Real.sqrt_nonneg π)
  linarith only [hu]

end Merged
end FourEqualAreas.Lower
