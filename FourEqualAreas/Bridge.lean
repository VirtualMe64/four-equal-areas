import FourEqualAreas.StraightEdge
import FourEqualAreas.Additivity
import FourEqualAreas.Division
import FourEqualAreas.PathData
import FourEqualAreas.UpperBound
import FourEqualAreas.Outside

/-! Two open geometric propositions. They separate the approximation issue
from constructing finite planar data. The outer boundary is proved separately.
Neither proposition is declared as an axiom. -/

noncomputable section
open Real Set MeasureTheory
open scoped ENNReal

namespace FourEqualAreas

/-- The open components and all their areas have already been constructed.
The remaining task is to build paths and measure the interior edges for
those components. -/
structure Realization (A : Cells) (D : ∀ i, Division (A i)) where
  data : Lower.PathData (fun i => (D i).color)
  budget : data.B = ∑ i, ∑ j, data.components.perim i j
  edges : ∀ i j, EdgeLength ((D i).part j) (data.components.perim i j)

/-- Open step 2. Realize the finite geometric measurements on the components. -/
def PolygonalGeometry : Prop :=
  ∀ A : Cells, PolygonPartition A → ∀ D : (∀ i, Division (A i)), Nonempty (Realization A D)

theorem Realization.relative_bound {A : Cells} {D : ∀ i, Division (A i)}
    (R : Realization A D) (hp : polygonal A) :
    ENNReal.ofReal (target - 4) ≤ relativeSum A := by
  have he : target - 4 ≤ R.data.B := by linarith only [R.data.lower_bound]
  rw [R.budget] at he
  have hn (i : Fin 4) (j : Fin (D i).color.n) : 0 ≤ R.data.components.perim i j :=
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (R.data.components.piece i j)
  refine (ENNReal.ofReal_le_ofReal he).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hn i j))]
  apply Finset.sum_le_sum
  intro i _
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hn i j)]
  exact (Finset.sum_le_sum fun j _ => (R.edges i j).le_relative ((D i).contained j)).trans
    ((D i).relative_additive hp).le

theorem polygonal_bound (hg : PolygonalGeometry) {A : Cells} (ha : PolygonPartition A) :
    ENNReal.ofReal target ≤ total A := by
  obtain ⟨D⟩ := ha.divisions
  obtain ⟨R⟩ := hg A ha D
  have hb := outer_boundary ha.admissible
  have hp : 0 ≤ target - 4 := by linarith only [target_bounds.1]
  have h := add_le_add_right (R.relative_bound ha.finite) (4 : ℝ≥0∞)
  have he : ENNReal.ofReal (target - 4) + 4 = ENNReal.ofReal target := by
    have hu := ENNReal.ofReal_add hp (show (0:ℝ) ≤ 4 by norm_num)
    simpa using hu.symm
  rw [he, add_comm] at h
  exact h.trans hb

/-- Conditional conclusion. Both arguments remain open in this development. -/
theorem conjecture_of_geometry (hd : PolygonalDensity) (hg : PolygonalGeometry) : Conjecture := by
  apply conjecture_iff_lower_bound.mpr
  intro A ha
  by_cases hf : total A = ∞
  · rw [hf]; exact le_top
  apply (ENNReal.ofReal_le_iff_le_toReal hf).mpr
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨P,hP,hc⟩ := hd A ha hf ε hε
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg ENNReal.toReal_nonneg hε.le)).mp ((polygonal_bound hg hP).trans hc)

end FourEqualAreas
