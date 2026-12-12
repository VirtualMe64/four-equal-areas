import FourEqualAreas.Reduction
import FourEqualAreas.SquareCut
import FourEqualAreas.Separation

/-! The numerical isoperimetric inputs to the finite reduction can instead
be supplied by explicit path families. The geometry must supply placements,
local contacts and path families. Noncrossing is proved from these inputs. -/

noncomputable section
open Real Finset

namespace FourEqualAreas.Lower

/-- Once cells occupy the four corners in cyclic order, provide the paths
and projected segments for any opposite pair lacking a common edge. -/
structure Corners (C : Idx → Color) (N : Network) extends Placement N where
  missing : ∀ i : Idx, N.link (order i) (order (i+2)) = 0 →
    ∃ O : Opposite C N, O.i = order i ∧ O.j = order (i+2)

theorem Corners.exists_opposite {C : Idx → Color} {N : Network} (T : Corners C N) :
    Nonempty (Opposite C N) := by
  rcases T.toPlacement.absent with h | h
  · obtain ⟨O,_⟩ := T.missing 0 h
    exact ⟨O⟩
  · obtain ⟨O,_⟩ := T.missing 1 h
    exact ⟨O⟩

structure PathData (C : Idx → Color) where
  B : ℝ
  D : Contacts
  N : Network
  components : ComponentCuts C D B
  reassignment : (∑ i, N.p i) + 2*D.removed ≤ B
  area : Idx → ℝ
  contains : ∀ i, (C i).a ≤ area i
  full : ∑ i, area i = 1
  single : ∀ i, CutPaths (area i) (N.p i)
  pair : ∀ i j, i ≠ j → CutPaths (area i + area j) (N.cut i j)
  arcs : Idx → ℕ
  corners : Idx → ℕ
  count : ∑ i, corners i = 4
  interior : ∀ i, arcs i = 0 → Nonempty (Corner.Sweep 4 (C i).a (N.p i))
  repeated : ∀ i, 2 ≤ arcs i → Nonempty (Alternating N i)
  side : ∀ i, arcs i = 1 → corners i = 0 → Nonempty (Corner.Sweep 2 (C i).a (N.p i))
  spanning : ∀ i, arcs i = 1 → corners i = 2 → Spans (N.p i)
  placement : (∀ i, arcs i = 1) → (∀ i, corners i = 1) → Nonempty (Corners C N)

namespace PathData

variable {C : Idx → Color}

def measurements (F : PathData C) : FiniteData where
  B := F.B
  C := C
  D := F.D
  N := F.N
  component_iso := F.components.component_iso
  minor_iso := F.components.minor_iso
  reassignment := F.reassignment
  cells := {
    area := F.area
    contains := F.contains
    full := F.full
    single := fun i => (F.single i).profile_bound
    pair := fun i j hn => (F.pair i j hn).profile_bound }
  boundary := {
    arcs := F.arcs
    corners := F.corners
    count := F.count
    interior := fun i hi => (F.interior i hi).elim fun S => S.plane (C i).a_nonneg
    crosscut := fun i hi => (F.repeated i hi).elim fun T => T.separates
    side := fun i hi hj => (F.side i hi hj).elim fun S => S.half_plane (C i).a_nonneg
    spanning := fun i hi hj => (F.spanning i hi hj).one_le }
  opposite := fun ha hc => (F.placement ha hc).elim fun T => T.exists_opposite

theorem lower_bound (F : PathData C) : target ≤ 4 + F.B :=
  finite_lower_bound F.measurements

end PathData
end FourEqualAreas.Lower
