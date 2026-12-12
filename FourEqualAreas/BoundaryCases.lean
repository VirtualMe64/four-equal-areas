import FourEqualAreas.Profile

/-! Case analysis for the boundary of the four merged cells. All geometric
inputs, including the crosscut implication, are explicit fields of BoundaryData. -/

noncomputable section
open Real Finset

namespace FourEqualAreas.Lower

/-- Arcs are connected portions of the outside boundary, ignoring isolated
points. The geometric content of these conditions still has to be supplied
for an actual polygonal partition. -/
structure BoundaryData (C : Idx → Color) (N : Network) where
  arcs : Idx → ℕ
  corners : Idx → ℕ
  count : ∑ i, corners i = 4
  interior : ∀ i, arcs i = 0 → 2 * (√π * √(C i).a) ≤ N.p i
  crosscut : ∀ i, 2 ≤ arcs i → N.separates i
  side : ∀ i, arcs i = 1 → corners i = 0 → √(2 * π * (C i).a) ≤ N.p i
  spanning : ∀ i, arcs i = 1 → corners i = 2 → 1 ≤ N.p i

def charge (C : Idx → Color) (N : Network) (i : Idx) := N.p i + fee (C i).a

/-- The estimates that any putative strict improvement must satisfy. -/
structure Small (C : Idx → Color) (N : Network) : Prop where
  big : large C
  iso : ∀ i, √π * √(C i).a ≤ N.p i
  cut : ∀ i j, i ≠ j → 0.85 ≤ N.cut i j
  cost : ∑ i, charge C N i < target - 4

namespace Small

variable {C : Idx → Color} {N : Network}

theorem floor (h : Small C N) (i : Idx) : √π/2 ≤ charge C N i :=
  charge_floor (C i).a_nonneg (C i).a_le (h.big i).le (h.iso i)

theorem no_separator (h : Small C N) (i : Idx) : ¬ N.separates i := by
  intro hs
  obtain ⟨j,hn,hj⟩ := N.isolated hs
  have hd := doubled_floor (C j).a_nonneg (C j).a_le (h.big j).le
    (mul_le_mul_of_nonneg_left (h.iso j) (by norm_num : (0:ℝ) ≤ 2))
  have hs' := (sum_except_two _ h.floor hn).trans_lt h.cost
  unfold charge at hs'
  linarith only [hs', hd, hj, h.cut i j hn, fee_nonneg (C i).a, sqrt_pi_lower, target_bounds.2]

theorem one_arc (h : Small C N) (T : BoundaryData C N) (i : Idx) : T.arcs i = 1 := by
  have h₁ : ¬ 2 ≤ T.arcs i := fun he => h.no_separator i (T.crosscut i he)
  have h₀ : T.arcs i ≠ 0 := by
    intro he
    have hd := doubled_floor (C i).a_nonneg (C i).a_le (h.big i).le (T.interior i he)
    have hs := (sum_except _ h.floor i).trans_lt h.cost
    unfold charge at hs
    linarith only [hs, hd, sqrt_pi_lower, target_bounds.2]
  omega

theorem misses (h : Small C N) (T : BoundaryData C N) {i : Idx} (hi : T.corners i = 0) :
    1.1793 ≤ charge C N i :=
  one_side_floor (C i).a_nonneg (C i).a_le (h.big i).le (T.side i (h.one_arc T i) hi)

theorem no_missing_pair (h : Small C N) (T : BoundaryData C N) {i j : Idx} (hn : i ≠ j)
    (hi : T.corners i = 0) (hj : T.corners j = 0) : False := by
  have hs := (sum_except_two _ h.floor hn).trans_lt h.cost
  linarith only [hs, h.misses T hi, h.misses T hj, sqrt_pi_lower, target_bounds.2]

theorem no_missing_double (h : Small C N) (T : BoundaryData C N) {i j : Idx} (hn : i ≠ j)
    (hi : T.corners i = 0) (hj : T.corners j = 2) : False := by
  have hs := (sum_except_two _ h.floor hn).trans_lt h.cost
  have he : 1 ≤ charge C N j := (T.spanning j (h.one_arc T j) hj).trans
    (le_add_of_nonneg_right (fee_nonneg _))
  linarith only [hs, h.misses T hi, he, sqrt_pi_lower, target_bounds.2]

/-- Four nonnegative counts summing to four either are all one, or include
a zero paired with a second zero or a two. -/
theorem count_cases (f : Idx → ℕ) (hs : ∑ i, f i = 4)
    (h : ∀ i j, i ≠ j → f i = 0 → f j ≠ 0 ∧ f j ≠ 2) : ∀ i, f i = 1 := by
  have hz (i : Idx) : f i ≠ 0 := by
    intro hi
    have hsum : ∑ j ∈ univ.erase i, f j = 4 := by
      rw [← add_sum_erase _ f (mem_univ i)] at hs
      simpa only [hi, zero_add] using hs
    have ones (j : Idx) (hj : j ∈ univ.erase i) : 1 ≤ f j :=
      Nat.one_le_iff_ne_zero.mpr (h i j (mem_erase.mp hj).1.symm hi).1
    have eq (j : Idx) (hj : j ∈ univ.erase i) : f j = 1 := by
      have hrest := sum_le_sum (s := (univ.erase i).erase j)
        (fun k hk => ones k (mem_erase.mp hk).2)
      rw [sum_const, card_erase_of_mem hj, card_erase_of_mem (mem_univ i)] at hrest
      rw [← add_sum_erase _ f hj] at hsum
      norm_num [Idx] at hrest
      have hn := h i j (mem_erase.mp hj).1.symm hi
      omega
    rw [sum_congr rfl eq, sum_const, card_erase_of_mem (mem_univ i)] at hsum
    norm_num [Idx] at hsum
  intro i
  by_contra he
  have hlo (j : Idx) : 1 ≤ f j := Nat.one_le_iff_ne_zero.mpr (hz j)
  have hlt : 1 < f i := lt_of_le_of_ne (hlo i) (Ne.symm he)
  have hu := sum_lt_sum (s := univ) (fun j _ => hlo j) ⟨i,mem_univ i,hlt⟩
  norm_num [hs, Idx] at hu

theorem one_corner (h : Small C N) (T : BoundaryData C N) : ∀ i, T.corners i = 1 := by
  apply count_cases T.corners T.count
  exact fun _ _ hn hi =>
    ⟨fun hj => h.no_missing_pair T hn hi hj, fun hj => h.no_missing_double T hn hi hj⟩

end Small
end FourEqualAreas.Lower
