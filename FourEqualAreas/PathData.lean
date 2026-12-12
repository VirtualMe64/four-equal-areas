import FourEqualAreas.Reduction
import FourEqualAreas.SquareCut
import FourEqualAreas.Separation

/-! Collect the cut and boundary estimates for the numerical reduction.
The mesh supplies them using projections and weighted edge inequalities,
given the sharp corner witnesses in the one-corner case. -/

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
  single : ∀ i, profile (area i) ≤ N.p i
  pair : ∀ i j, i ≠ j → profile (area i + area j) ≤ N.cut i j
  corners : Idx → ℕ
  count : ∑ i, corners i = 4
  side : ∀ i, ¬ N.separates i → corners i = 0 → √(2 * π * (C i).a) ≤ N.p i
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
    single := F.single
    pair := F.pair }
  boundary := {
    corners := F.corners
    count := F.count
    side := F.side
    spanning := F.spanning }
  opposite := F.opposite

theorem lower_bound (F : PathData C) : target ≤ 4 + F.B :=
  finite_lower_bound F.measurements

end PathData
end FourEqualAreas.Lower
