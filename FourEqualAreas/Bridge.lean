import FourEqualAreas.EdgeMesh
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

/-- Both the component areas and the finite lists of straight boundary
segments are supplied. Construct the contact and path data for those lengths. -/
structure Realization {A : Cells} {D : ∀ i, Division (A i)} (M : EdgeMesh D) where
  data : Lower.PathData (fun i => (D i).color)
  budget : data.B = ∑ i, ∑ j, data.components.perim i j
  lengths : ∀ i j, data.components.perim i j = (M.lists i j).length

/-- Open step 2. Build the contact, merging and path data on a polygonal mesh. -/
def PolygonalGeometry : Prop :=
  ∀ A : Cells, PolygonPartition A → ∀ (D : ∀ i, Division (A i)) (M : EdgeMesh D),
    Nonempty (Realization M)

theorem Realization.relative_bound {A : Cells} {D : ∀ i, Division (A i)}
    {M : EdgeMesh D} (R : Realization M) (hp : polygonal A) :
    ENNReal.ofReal (target - 4) ≤ relativeSum A := by
  have he : target - 4 ≤ R.data.B := by linarith only [R.data.lower_bound]
  rw [R.budget] at he
  simp_rw [R.lengths] at he
  exact (ENNReal.ofReal_le_ofReal he).trans (M.le_relativeSum hp)

theorem polygonal_bound (hg : PolygonalGeometry) {A : Cells} (ha : PolygonPartition A) :
    ENNReal.ofReal target ≤ total A := by
  obtain ⟨D⟩ := ha.divisions
  obtain ⟨M⟩ := ha.finite.mesh D
  obtain ⟨R⟩ := hg A ha D M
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
