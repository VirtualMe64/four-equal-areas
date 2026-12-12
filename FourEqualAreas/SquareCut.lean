import FourEqualAreas.Profile
import FourEqualAreas.Projection
import FourEqualAreas.Isoperimetric

/-! Sufficient path data for the relative isoperimetric inequality in a
square. A spanning cut has unit length by projection. Otherwise the smaller
area can be covered by the absolute swept areas of several families of paths. -/

noncomputable section
open Real Finset

namespace FourEqualAreas.Lower

/-- The segments can be rotated so that their common projection direction
agrees with the one used by the diagonal projection lemma. -/
def Spans (p : ℝ) := ∃ S : Segments, S.crosses 0 1 ∧ S.length ≤ p

theorem Spans.one_le {p : ℝ} (h : Spans p) : 1 ≤ p := by
  obtain ⟨S,hc,hp⟩ := h
  simpa using (S.projection_bound hc).trans hp

/-- There can be many paths at different scales. Only a bound on the
smaller of the two areas is required. -/
structure Pieces (x p : ℝ) where
  n : ℕ
  area : Fin n → ℝ
  cost : Fin n → ℝ
  nonneg : ∀ j, 0 ≤ area j
  cover : min x (1-x) ≤ ∑ j, area j
  bound : ∑ j, cost j ≤ p
  paths : ∀ j, Corner.Sweep 1 (area j) (cost j)

theorem Pieces.profile_le_cost {x p : ℝ} (D : Pieces x p) : profile x ≤ p := by
  have h : profile x ≤ √π * √(min x (1-x)) := by
    rw [← Real.sqrt_mul pi_pos.le]
    unfold profile
    rcases le_total x (1-x) with hl | hr
    · rw [min_eq_left hl]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [min_eq_right hr]
      exact (min_le_right _ _).trans (min_le_right _ _)
  refine (h.trans (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt D.cover).trans (sqrt_sum _ _ D.nonneg)) (Real.sqrt_nonneg π))).trans ?_
  rw [mul_sum]
  refine le_trans ?_ D.bound
  apply sum_le_sum
  intro j _
  rw [← Real.sqrt_mul pi_pos.le]
  exact (D.paths j).quadrant (D.nonneg j)

def CutPaths (x p : ℝ) : Prop := Spans p ∨ Nonempty (Pieces x p)

theorem CutPaths.profile_bound {x p : ℝ} (h : CutPaths x p) : profile x ≤ p := by
  unfold CutPaths at h
  rcases h with h | hn
  · exact (min_le_left _ _).trans h.one_le
  · exact hn.elim fun D => D.profile_le_cost

/-- The component perimeters are relative to the open square. -/
structure ComponentCuts (C : Idx → Color) (D : Contacts) (B : ℝ) where
  perim : ∀ i, Fin (C i).n → ℝ
  paths : ∀ i j, CutPaths ((C i).size j) (perim i j)
  all : (∑ i, ∑ j, perim i j) ≤ B
  small : (∑ i, ∑ j ∈ univ.erase (C i).core, perim i j) ≤ D.q + 2*D.b

namespace ComponentCuts

variable {C : Idx → Color} {D : Contacts} {B : ℝ}

theorem piece (T : ComponentCuts C D B) (i : Idx) (j : Fin (C i).n) :
    √π * √((C i).size j) ≤ T.perim i j :=
  (profile_le ((C i).nonneg j) (((C i).largest j).trans (C i).a_le)).trans
    (T.paths i j).profile_bound

theorem component_iso (T : ComponentCuts C D B) : √π * (∑ i, (C i).weight) ≤ B := by
  refine le_trans ?_ T.all
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Color.weight, mul_sum]
  exact sum_le_sum fun j _ => T.piece i j

theorem minor_iso (T : ComponentCuts C D B) : √π * (∑ i, (C i).others) ≤ D.q + 2*D.b := by
  refine le_trans ?_ T.small
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Color.others, mul_sum]
  exact sum_le_sum fun j _ => T.piece i j

end ComponentCuts
end FourEqualAreas.Lower
