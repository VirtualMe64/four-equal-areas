import FourEqualAreas.NoCorners
import FourEqualAreas.OppositeGap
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

open Lower

/-- The remaining path and boundary requirements on the measured mesh.
All areas, contact lengths, corner labels and the assignment are fixed. -/
structure Realization {A : Cells} (ha : PolygonPartition A)
    {D : ∀ i, Division (A i)} {M : EdgeMesh D} (P : M.Pairing) where
  component : ∀ i j, CutPaths ((D i).color.size j) (∑ d, P.weight ⟨i,j⟩ d)
  single : ∀ i, CutPaths (P.area i) (P.network.p i)
  pair : ∀ i j, i ≠ j → CutPaths (P.area i + P.area j) (P.network.cut i j)
  side : ∀ i, P.onOneSide i → P.count ha i = 0 →
    Nonempty (Corner.Sweep 2 (D i).color.a (P.network.p i))
  first : (∀ i, ¬ P.network.separates i) → (∀ i, P.count ha i = 1) →
    P.network.link (P.label ha 0) (P.label ha 2) = 0 →
      Nonempty (P.Caps false (P.label ha 0) (P.label ha 2))
  second : (∀ i, ¬ P.network.separates i) → (∀ i, P.count ha i = 1) →
    P.network.link (P.label ha 1) (P.label ha 3) = 0 →
      Nonempty (P.Caps true (P.label ha 1) (P.label ha 3))

/-- Open step 2. Extract paths and boundary information for the merged partition. -/
def PolygonalGeometry : Prop :=
  ∀ (A : Cells) (ha : PolygonPartition A) (D : ∀ i, Division (A i))
    (M : EdgeMesh D) (P : M.Pairing), Nonempty (Realization ha P)

namespace Realization

variable {A : Cells} {ha : PolygonPartition A} {D : ∀ i, Division (A i)}
  {M : EdgeMesh D} {P : M.Pairing} (R : Realization ha P)

/-- Populate the original numerical reduction using the measured graph. -/
def data : PathData (fun i => (D i).color) where
  B := ∑ c, ∑ d, P.weight c d
  D := P.contacts
  N := P.network
  components := {
    perim := fun i j => ∑ d, P.weight ⟨i,j⟩ d
    paths := R.component
    all := by rw [Fintype.sum_sigma (fun c => ∑ d, P.weight c d)]
    small := P.small_cost.le }
  reassignment := P.reassignment.le
  area := P.area
  contains := P.contains
  full := P.full
  single := R.single
  pair := R.pair
  corners := P.count ha
  count := P.count_total ha
  side := fun i hn hc => R.side i (P.no_corners ha hn hc) hc
  spanning := fun _ hn hc => P.two_corners ha hn hc
  opposite := fun hn hc => P.caps_opposite ha hn hc (R.first hn hc) (R.second hn hc)

include R in
theorem contact_bound :
    ENNReal.ofReal (target - 4) ≤ ENNReal.ofReal (∑ c, ∑ d, P.weight c d) := by
  have he : target - 4 ≤ R.data.B := by linarith only [R.data.lower_bound]
  exact ENNReal.ofReal_le_ofReal he

end Realization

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
