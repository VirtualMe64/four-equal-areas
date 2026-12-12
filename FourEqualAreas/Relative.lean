import FourEqualAreas.Problem

/-! Relative variation of the four cells in the open unit square. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace FourEqualAreas

/-- Relative variation in the open square. -/
def relative (E : Set Plane) : ℝ≥0∞ :=
  ⨆ X : {X : Plane → Plane // TestField X ∧ tsupport X ⊆ interior square},
    ENNReal.ofReal (∫ z in E, divergence X.val z)

theorem relative_le (E : Set Plane) : relative E ≤ perimeter E := by
  apply iSup_le
  intro X
  exact le_iSup (fun Y : {Y : Plane → Plane // TestField Y} =>
    ENNReal.ofReal (∫ z in E, divergence Y.val z)) ⟨X.val, X.property.1⟩

def relativeSum (A : Cells) : ℝ≥0∞ := ∑ i, relative (A i)

end FourEqualAreas
