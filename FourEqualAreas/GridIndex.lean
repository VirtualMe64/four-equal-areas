import FourEqualAreas.Problem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite square-grid argument for the two-dimensional intermediate
value theorem. The horizontal and vertical edge terms cancel in pairs. -/

namespace FourEqualAreas.Grid
open Finset

abbrev Label := ℕ → ℕ → ℤ

def H (A B : Label) (i j : ℕ) := A i j * (B (i+1) j - B i j)
def V (A B : Label) (i j : ℕ) := A i j * (B i (j+1) - B i j)

def index (A B : Label) (i j : ℕ) :=
  (H A B i j - H A B i (j+1)) + (V A B (i+1) j - V A B i j)

def flat (A : Label) (i j : ℕ) : Prop :=
  A (i+1) j = A i j ∧ A i (j+1) = A i j ∧ A (i+1) (j+1) = A i j

theorem flat_zero {A B : Label} {i j : ℕ} (h : flat A i j ∨ flat B i j) :
    index A B i j = 0 := by
  rcases h with h | h <;> simp only [index, H, V, h.1, h.2.1, h.2.2] <;> ring

theorem index_sum (A B : Label) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, index A B i j) =
      (∑ i ∈ range n, (H A B i 0 - H A B i n)) +
        (∑ j ∈ range n, (V A B n j - V A B 0 j)) := by
  simp only [index, sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    exact sum_range_sub' (H A B i) n
  · rw [sum_comm]
    apply sum_congr rfl
    intro j _
    exact sum_range_sub (fun i => V A B i j) n

theorem nonflat {A B : Label} {n : ℕ}
    (ha : ∀ j ≤ n, A 0 j = 0 ∧ A n j = 1)
    (hb : ∀ i ≤ n, B i 0 = 0 ∧ B i n = 1) :
    ∃ i < n, ∃ j < n, ¬ flat A i j ∧ ¬ flat B i j := by
  by_contra h
  have h₀ : (∑ i ∈ range n, ∑ j ∈ range n, index A B i j) = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => flat_zero ?_
    by_cases hf : flat A i j
    · exact Or.inl hf
    · exact Or.inr (by_contra fun hg => h ⟨i,mem_range.mp hi,j,mem_range.mp hj,hf,hg⟩)
  have h₁ : (∑ i ∈ range n, (H A B i 0 - H A B i n)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hl := mem_range.mp hi
    simp [H, (hb i hl.le).1, (hb i hl.le).2, (hb (i+1) hl).1, (hb (i+1) hl).2]
  have h₂ : (∑ j ∈ range n, (V A B n j - V A B 0 j)) = 1 := by
    calc
      _ = ∑ j ∈ range n, (B n (j+1) - B n j) := by
        apply sum_congr rfl
        intro j hj
        simp [V, (ha j (mem_range.mp hj).le).1, (ha j (mem_range.mp hj).le).2]
      _ = 1 := by rw [sum_range_sub, (hb n le_rfl).2, (hb n le_rfl).1, sub_zero]
  rw [index_sum, h₁, h₂] at h₀
  norm_num at h₀

end FourEqualAreas.Grid
