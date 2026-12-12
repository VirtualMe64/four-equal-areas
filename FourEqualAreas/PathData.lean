import FourEqualAreas.Reduction
import FourEqualAreas.SquareCut
import FourEqualAreas.Separation

/-! The numerical isoperimetric inputs to the finite reduction can instead
be supplied by explicit path families. The mesh now supplies the contact map,
corner labels and gap estimate. The chain witnesses remain geometric inputs. -/

noncomputable section
open Real Finset

namespace FourEqualAreas.Lower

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
  corners : Idx → ℕ
  count : ∑ i, corners i = 4
  side : ∀ i, ¬ N.separates i → corners i = 0 → Nonempty (Corner.Sweep 2 (C i).a (N.p i))
  spanning : ∀ i, ¬ N.separates i → corners i = 2 → 1 ≤ N.p i
  opposite : (∀ i, ¬ N.separates i) → (∀ i, corners i = 1) →
    Nonempty (Opposite C N)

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
    corners := F.corners
    count := F.count
    side := fun i hi hj => (F.side i hi hj).elim fun S => S.half_plane (C i).a_nonneg
    spanning := F.spanning }
  opposite := F.opposite

theorem lower_bound (F : PathData C) : target ≤ 4 + F.B :=
  finite_lower_bound F.measurements

end PathData
end FourEqualAreas.Lower
