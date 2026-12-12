import FourEqualAreas.Constants

/-! Component area estimates used before reassignment. The square-root
isoperimetric estimates enter as explicit hypotheses in the reduction. -/

noncomputable section
open Real Finset

namespace FourEqualAreas.Lower

theorem sqrt_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    √(∑ i ∈ s, f i) ≤ ∑ i ∈ s, √(f i) := by
  refine Real.sqrt_le_iff.mpr ⟨sum_nonneg fun _ _ => Real.sqrt_nonneg _, ?_⟩
  rw [sq, sum_mul]
  apply sum_le_sum
  intro i hi
  have h : √(f i) ≤ ∑ j ∈ s, √(f j) := single_le_sum (fun _ _ => Real.sqrt_nonneg _) hi
  exact (Real.mul_self_sqrt (hf i)).symm.le.trans
    (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))

/-- Finite list of component areas for one color, with a largest component. -/
structure Color where
  n : ℕ
  size : Fin n → ℝ
  core : Fin n
  nonneg : ∀ j, 0 ≤ size j
  largest : ∀ j, size j ≤ size core
  quarter : ∑ j, size j = 1/4

namespace Color

def a (C : Color) := C.size C.core
def weight (C : Color) := ∑ j, √(C.size j)
def others (C : Color) := ∑ j ∈ univ.erase C.core, √(C.size j)

theorem a_nonneg (C : Color) : 0 ≤ C.a := C.nonneg C.core

theorem a_le (C : Color) : C.a ≤ 1/4 := by
  rw [← C.quarter]
  exact single_le_sum (fun j _ => C.nonneg j) (mem_univ C.core)

theorem weight_le_product (C : Color) : 1/4 ≤ √C.a * C.weight := by
  rw [← C.quarter, weight, mul_sum]
  apply sum_le_sum
  intro j _
  exact (Real.mul_self_sqrt (C.nonneg j)).symm.le.trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (C.largest j)) (Real.sqrt_nonneg _))

theorem half_le_weight (C : Color) : 1/2 ≤ C.weight := by
  have h := sqrt_sum univ C.size C.nonneg
  rw [C.quarter] at h
  exact (Real.le_sqrt_of_sq_le (by norm_num : ((1:ℝ)/2)^2 ≤ 1/4)).trans h

theorem deficit_bound (C : Color) : √(1/4-C.a) ≤ C.others := by
  have h := sqrt_sum (univ.erase C.core) C.size C.nonneg
  rw [sum_erase_eq_sub (mem_univ C.core), C.quarter] at h
  exact h

end Color

theorem sum_except (f : Fin 4 → ℝ) {b : ℝ} (hf : ∀ i, b ≤ f i) (i : Fin 4) :
    f i + 3*b ≤ ∑ j, f j := by
  rw [← add_sum_erase univ f (mem_univ i)]
  have h := sum_le_sum (s := univ.erase i) (fun j _ => hf j)
  simpa [sum_const, card_erase_of_mem (mem_univ i), nsmul_eq_mul] using
    add_le_add_left h (f i)

theorem sum_except_two (f : Fin 4 → ℝ) {b : ℝ} (hf : ∀ i, b ≤ f i) {i j : Fin 4} (hn : i ≠ j) :
    f i + f j + 2*b ≤ ∑ k, f k := by
  have hj : j ∈ univ.erase i := mem_erase_of_ne_of_mem hn.symm (mem_univ j)
  rw [← add_sum_erase univ f (mem_univ i), ← add_sum_erase _ f hj, add_assoc]
  have h := sum_le_sum (s := (univ.erase i).erase j) (fun k _ => hf k)
  simpa [sum_const, card_erase_of_mem hj, card_erase_of_mem (mem_univ i), nsmul_eq_mul] using
    add_le_add_left (add_le_add_left h (f j)) (f i)

/-- A small counterexample would have a substantial component in every color.
This uses a slightly weaker cutoff than the draft to avoid a concavity argument. -/
theorem core_size (C : Fin 4 → Color) {B : ℝ} (hb : B < target - 4)
    (hiso : √π * (∑ j, (C j).weight) ≤ B) (i : Fin 4) : 0.342 < √(C i).a := by
  have h := sum_except (fun j => (C j).weight) (fun j => (C j).half_le_weight) i
  have ht : (C i).weight < 0.73 := by
    by_contra! hge
    have hsum : 2.23 ≤ ∑ j, (C j).weight := by linarith only [h, hge]
    have he := mul_le_mul sqrt_pi_lower.le hsum (by norm_num) (Real.sqrt_nonneg _)
    linarith only [he, hiso, hb, target_bounds.2]
  by_contra! hle
  have he := mul_le_mul hle ht.le (by linarith only [(C i).half_le_weight]) (by norm_num)
  linarith only [he, (C i).weight_le_product]

end FourEqualAreas.Lower
