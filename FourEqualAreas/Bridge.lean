import FourEqualAreas.Weights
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

/-- Every admissible polygonal partition has a finite component graph.
Its directed contact weights, plus the four exterior sides, are a lower
bound for the total perimeter. This step does not need clean corners. -/
theorem polygonal.measured_contacts {A : Cells} (hp : polygonal A) (ha : Admissible A) :
    ∃ (D : ∀ i, Division (A i)) (M : EdgeMesh D) (P : M.Pairing),
      4 + ENNReal.ofReal (∑ c, ∑ d, P.weight c d) ≤ total A := by
  obtain ⟨D⟩ := hp.divisions ha
  obtain ⟨M⟩ := hp.mesh D
  obtain ⟨P⟩ := M.pairing ha
  exact ⟨D,M,P,(add_le_add (le_refl 4) (P.bound hp)).trans (outer_boundary ha)⟩

/-- The components and their symmetric contact weights are supplied.
Build compatible merging, boundary and path data for these measurements. -/
structure Realization {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D}
    (P : M.Pairing) where
  data : Lower.PathData (fun i => (D i).color)
  budget : data.B = ∑ i, ∑ j, data.components.perim i j
  lengths : ∀ i j, data.components.perim i j = ∑ d, P.weight ⟨i,j⟩ d

/-- Open step 2. Build the merging and path data starting with measured contacts. -/
def PolygonalGeometry : Prop :=
  ∀ A : Cells, PolygonPartition A → ∀ (D : ∀ i, Division (A i)) (M : EdgeMesh D) (P : M.Pairing),
    Nonempty (Realization P)

theorem Realization.contact_bound {A : Cells} {D : ∀ i, Division (A i)}
    {M : EdgeMesh D} {P : M.Pairing} (R : Realization P) :
    ENNReal.ofReal (target - 4) ≤ ENNReal.ofReal (∑ c, ∑ d, P.weight c d) := by
  have he : target - 4 ≤ R.data.B := by linarith only [R.data.lower_bound]
  rw [R.budget] at he
  simp_rw [R.lengths] at he
  rw [Fintype.sum_sigma]
  exact ENNReal.ofReal_le_ofReal he

theorem polygonal_bound (hg : PolygonalGeometry) {A : Cells} (ha : PolygonPartition A) :
    ENNReal.ofReal target ≤ total A := by
  obtain ⟨D,M,P,hb⟩ := ha.finite.measured_contacts ha.admissible
  obtain ⟨R⟩ := hg A ha D M P
  have hp : 0 ≤ target - 4 := by linarith only [target_bounds.1]
  have h := add_le_add_right R.contact_bound (4 : ℝ≥0∞)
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
