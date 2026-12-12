import FourEqualAreas.MeshCorners
import FourEqualAreas.UpperBound
import FourEqualAreas.Outside

/-! The polygonal lower bound follows from the measured mesh. Exact-area
density remains an explicit argument for the general conclusion. -/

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

open Lower

namespace EdgeMesh.Pairing

variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D} (P : M.Pairing)
    (ha : PolygonPartition A)

/-- Populate all the data in the finite reduction from the measured graph. -/
def data (ha : PolygonPartition A) : PathData (fun i => (D i).color) where
  B := ∑ c, ∑ d, P.weight c d
  D := P.contacts
  N := P.network
  components := {
    perim := fun i j => ∑ d, P.weight ⟨i,j⟩ d
    bounds := P.component_profile ha.admissible
    all := by rw [Fintype.sum_sigma (fun c => ∑ d, P.weight c d)]
    small := P.small_cost.le }
  reassignment := P.reassignment.le
  area := P.area
  contains := P.contains
  full := P.full
  single := P.single_profile ha.admissible
  pair := P.pair_profile ha.admissible
  corners := P.count ha
  count := P.count_total ha
  side := fun _ hn hc => P.no_corner_cost ha hn hc
  spanning := fun _ hn hc => P.two_corners ha hn hc
  opposite := P.actual_opposite ha

include ha in
theorem contact_bound :
    ENNReal.ofReal (target - 4) ≤ ENNReal.ofReal (∑ c, ∑ d, P.weight c d) := by
  have he : target - 4 ≤ (P.data ha).B := by linarith only [(P.data ha).lower_bound]
  exact ENNReal.ofReal_le_ofReal he

end EdgeMesh.Pairing

theorem polygonal_bound {A : Cells} (ha : PolygonPartition A) :
    ENNReal.ofReal target ≤ total A := by
  obtain ⟨D,M,P,hb⟩ := ha.finite.measured_contacts ha.admissible
  have hp : 0 ≤ target - 4 := by linarith only [target_bounds.1]
  have h := add_le_add_right (P.contact_bound ha) (4 : ℝ≥0∞)
  have he : ENNReal.ofReal (target - 4) + 4 = ENNReal.ofReal target := by
    have hu := ENNReal.ofReal_add hp (show (0:ℝ) ≤ 4 by norm_num)
    simpa using hu.symm
  rw [he, add_comm] at h
  exact h.trans hb

/-- Exact-area polygonal density suffices for the full conclusion. -/
theorem conjecture_of_density (hd : PolygonalDensity) : Conjecture := by
  apply conjecture_iff_lower_bound.mpr
  intro A ha
  by_cases hf : total A = ∞
  · rw [hf]; exact le_top
  apply (ENNReal.ofReal_le_iff_le_toReal hf).mpr
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨P,hP,hc⟩ := hd A ha hf ε hε
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg ENNReal.toReal_nonneg hε.le)).mp ((polygonal_bound hP).trans hc)

end FourEqualAreas
