import FourEqualAreas.Matching

/-! The adjacency weights of the actual components, counting each edge
once in each direction. The row sums recover the measured lengths. -/

noncomputable section
open Finset
open scoped ENNReal

namespace FourEqualAreas.EdgeMesh.Pairing

variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D} (P : M.Pairing)

def weight (c d : Piece D) : ℝ :=
  ∑ e : M.Side, if e.1 = c ∧ (P.mate e).1 = d then (M.edge e).len else 0

theorem nonneg (c d : Piece D) : 0 ≤ P.weight c d := by
  unfold weight
  exact sum_nonneg fun e _ => ite_nonneg (M.edge e).length_pos.le le_rfl

theorem positive (c d : Piece D) :
    0 < P.weight c d ↔ ∃ e : M.Side, e.1 = c ∧ (P.mate e).1 = d := by
  unfold weight
  rw [sum_pos_iff_of_nonneg (fun e _ => ite_nonneg (M.edge e).length_pos.le le_rfl)]
  apply exists_congr
  intro e
  by_cases h : e.1 = c ∧ (P.mate e).1 = d
  · rw [if_pos h]
    exact iff_of_true ⟨mem_univ _,(M.edge e).length_pos⟩ h
  · rw [if_neg h]
    exact iff_of_false (fun ht => lt_irrefl _ ht.2) h

theorem same_color {c d : Piece D} (h : c.1 = d.1) : P.weight c d = 0 := by
  apply le_antisymm _ (P.nonneg c d)
  apply le_of_not_gt
  rw [P.positive]
  rintro ⟨e,rfl,rfl⟩
  exact P.colors e h

theorem symm (c d : Piece D) : P.weight c d = P.weight d c := by
  unfold weight
  let m := Function.Involutive.toPerm P.mate P.twice
  rw [← Equiv.sum_comp m (fun e : M.Side =>
    if e.1 = d ∧ (P.mate e).1 = c then (M.edge e).len else 0)]
  apply sum_congr rfl
  intro e _
  change _ = if (P.mate e).1 = d ∧ (P.mate (P.mate e)).1 = c then (M.edge (P.mate e)).len else 0
  rw [P.twice, P.equal_length e]
  simp only [and_comm]

theorem row (c : Piece D) :
    ∑ d, P.weight c d = (M.lists c.1 c.2).length := by
  unfold weight
  rw [sum_comm]
  have h (e : M.Side) : (∑ d : Piece D,
      if e.1 = c ∧ (P.mate e).1 = d then (M.edge e).len else 0) =
      if e.1 = c then (M.edge e).len else 0 := by
    by_cases he : e.1 = c <;> simp [he]
  simp_rw [h]
  rw [Fintype.sum_sigma,sum_eq_single_of_mem c (mem_univ _)]
  · simp [edge,EdgeList.length]
  · intro d _ hd
    simp [hd]

theorem total_weight : (∑ c, ∑ d, P.weight c d) = M.length := by
  simp_rw [P.row]
  rw [Fintype.sum_sigma]
  rfl

theorem bound (ha : polygonal A) :
    ENNReal.ofReal (∑ c, ∑ d, P.weight c d) ≤ relativeSum A := by
  rw [P.total_weight]
  exact M.le_relativeSum ha

end FourEqualAreas.EdgeMesh.Pairing
