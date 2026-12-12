import FourEqualAreas.Constants
import Mathlib.Tactic.FinCases

/-!
# An explicit competitor

The two opposite curved cells are pieces of intersections of disks.
The diagonal belongs to cell 1 wherever it is outside the two caps.
-/

noncomputable section
open MeasureTheory Real
open scoped ENNReal
namespace FourEqualAreas

def offset : ℝ := radius * c

/-- In the nonnegative quadrant only the two disks with negative centers bind. -/
def inCap (x y : ℝ) : Prop :=
  (x + offset)^2 + y^2 ≤ radius^2 ∧ x^2 + (y + offset)^2 ≤ radius^2

theorem tip_on_arcs : (tip + offset)^2 + tip^2 = radius^2 := by
  have h : tip + offset = radius * cos α := by
    unfold tip offset
    rw [← cos_sub_sin]
    ring
  rw [h]
  unfold tip
  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

theorem offset_pos : 0 < offset := mul_pos radius_pos (by unfold c; positivity)

/-- The tip is a support point in the diagonal direction. -/
theorem cap_reach {x y : ℝ} (h : inCap x y) : x + y ≤ 2 * tip := by
  by_contra! hn
  have hpos : 0 < x + y - 2 * tip := by linarith only [hn]
  have hp : 0 < x + y + 2 * tip + 2 * offset := by
    linarith only [hn, tip_pos, offset_pos]
  nlinarith only [h.1, h.2, tip_on_arcs, sq_nonneg (x - y), mul_pos hpos hp]

theorem caps_separated {x y : ℝ} (h : inCap x y) : ¬inCap (1-x) (1-y) := by
  intro h'
  have hp : 0 < 1 - 2 * tip := pos_of_mul_pos_right gap_pos (Real.sqrt_nonneg 2)
  linarith only [cap_reach h, cap_reach h', hp]

def lower : Set Plane := {z | inCap (z 0) (z 1)}
def upper : Set Plane := {z | inCap (1 - z 0) (1 - z 1)}
def right : Set Plane := {z | z 1 ≤ z 0}

/-- Indices 0,1,2,3 represent the cells A,B,C,D in the diagram. -/
def candidate : Cells :=
  ![square ∩ lower, ((square \ lower) \ upper) ∩ right,
    square ∩ upper, ((square \ lower) \ upper) \ right]

theorem square_measurable : MeasurableSet square := by
  have e : square = ⋂ i : Fin 2, {z : Plane | z i ∈ Set.Icc (0 : ℝ) 1} := by
    ext z
    simp [square]
  rw [e]
  exact MeasurableSet.iInter fun i => (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).measurable
    measurableSet_Icc

theorem cap_measurable (x y : Plane → ℝ) (hx : Continuous x) (hy : Continuous y) :
    MeasurableSet {z | inCap (x z) (y z)} := by
  exact (measurableSet_le (((hx.add continuous_const).pow 2).add (hy.pow 2)).measurable
    measurable_const).inter (measurableSet_le
      ((hx.pow 2).add ((hy.add continuous_const).pow 2)).measurable measurable_const)

theorem candidate_measurable (i : Fin 4) : MeasurableSet (candidate i) := by
  have he (j : Fin 2) : Continuous (fun z : Plane => z j) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j
  have hl : MeasurableSet lower := cap_measurable _ _ (he 0) (he 1)
  have hu : MeasurableSet upper :=
    cap_measurable _ _ (continuous_const.sub (he 0)) (continuous_const.sub (he 1))
  have hr : MeasurableSet right := measurableSet_le (he 1).measurable (he 0).measurable
  have hm := (square_measurable.diff hl).diff hu
  fin_cases i
  · exact square_measurable.inter hl
  · exact hm.inter hr
  · exact square_measurable.inter hu
  · exact hm.diff hr

theorem candidate_subset (i : Fin 4) : candidate i ⊆ square := by
  fin_cases i
  · exact fun _ h => h.1
  · exact fun _ h => h.1.1.1
  · exact fun _ h => h.1
  · exact fun _ h => h.1.1.1

theorem candidate_disjoint {i j : Fin 4} (hne : i ≠ j) :
    candidate i ∩ candidate j = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro z
  have hd : z ∈ lower → z ∉ upper := fun h => caps_separated h
  fin_cases i <;> fin_cases j <;> first | (exact (hne rfl).elim) |
    (simp [candidate] ; tauto)

theorem candidate_covers : (⋃ i, candidate i) = square := by
  apply Set.Subset.antisymm (Set.iUnion_subset candidate_subset)
  intro z hz
  by_cases hl : z ∈ lower
  · exact Set.mem_iUnion.mpr ⟨0, hz, hl⟩
  by_cases hu : z ∈ upper
  · exact Set.mem_iUnion.mpr ⟨2, hz, hu⟩
  by_cases hr : z ∈ right
  · exact Set.mem_iUnion.mpr ⟨1, ⟨⟨hz, hl⟩, hu⟩, hr⟩
  · exact Set.mem_iUnion.mpr ⟨3, ⟨⟨hz, hl⟩, hu⟩, hr⟩

theorem candidate_admissible_iff :
    Admissible candidate ↔ ∀ i, volume (candidate i) = (1 / 4 : ℝ≥0∞) := by
  refine ⟨fun h => h.area, fun h => ⟨fun i => (candidate_measurable i).nullMeasurableSet,
    candidate_subset, h, ?_, ?_⟩⟩
  · intro i j hij
    rw [candidate_disjoint hij, measure_empty]
  · rw [candidate_covers, Set.diff_self, measure_empty]

end FourEqualAreas
