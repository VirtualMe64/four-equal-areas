import FourEqualAreas.Corner

/-! A finite collection of segments whose diagonal projections cover the gap
up to finitely many levels has at least the length of that gap. -/

noncomputable section
open Real Set MeasureTheory
open scoped ENNReal

namespace FourEqualAreas.Lower

def project (p : Corner.Point) := c * (p.1 + p.2)

theorem project_le (p q : Corner.Point) : |project q - project p| ≤ Corner.length p q := by
  have he : c^2 = 1/2 := by
    unfold c
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  unfold project Corner.length Corner.dist2
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, ← mul_sub, mul_pow, he]
  nlinarith only [sq_nonneg ((q.1 - p.1) - (q.2 - p.2))]

structure Segments where
  n : ℕ
  start : Fin n → Corner.Point
  stop : Fin n → Corner.Point

namespace Segments

def length (S : Segments) := ∑ j, Corner.length (S.start j) (S.stop j)

def levels (S : Segments) (j : Fin S.n) :=
  uIcc (project (S.start j)) (project (S.stop j))

def crosses (S : Segments) (a b : ℝ) : Prop :=
  ∃ E : Set ℝ, E.Finite ∧ Ioo a b ⊆ (⋃ j, S.levels j) ∪ E

theorem projection_bound (S : Segments) {a b : ℝ} (hc : S.crosses a b) :
    b - a ≤ S.length := by
  obtain ⟨E,hE,h⟩ := hc
  have hnn (j : Fin S.n) : 0 ≤ Corner.length (S.start j) (S.stop j) := Real.sqrt_nonneg _
  have hm (j : Fin S.n) :
      volume (S.levels j) ≤ ENNReal.ofReal (Corner.length (S.start j) (S.stop j)) := by
    unfold levels uIcc
    erw [Real.volume_Icc, max_sub_min_eq_abs]
    exact ENNReal.ofReal_le_ofReal (project_le _ _)
  have huv := (measure_mono (μ := volume) h).trans (measure_union_le _ _)
  rw [hE.measure_zero volume, add_zero, Real.volume_Ioo] at huv
  apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun j _ => hnn j)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hnn j)]
  refine (huv.trans (measure_iUnion_le _)).trans ?_
  rw [tsum_fintype]
  exact Finset.sum_le_sum fun j _ => hm j

end Segments
end FourEqualAreas.Lower
