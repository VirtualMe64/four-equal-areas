import FourEqualAreas.Problem

/-! A polygonal partition is given up to null sets by labeling the cells
of a finite arrangement of affine lines. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace FourEqualAreas

/-- A finite arrangement of lines. Signs may be assigned arbitrarily on
the lines themselves, since agreement with the cells is only almost everywhere. -/
def polygonal (A : Cells) : Prop :=
  ∃ (n : ℕ) (a b d : Fin n → ℝ) (label : (Fin n → Prop) → Fin 4),
    ∀ i, A i =ᵐ[volume] {z : Plane | z ∈ square ∧
      label (fun j => a j * z 0 + b j * z 1 ≤ d j) = i}

/-- No interior interface ends at a corner. -/
def cleanCorners (A : Cells) : Prop :=
  ∀ z : Plane, (∀ i, z i = 0 ∨ z i = 1) →
    ∃ (i : Fin 4) (δ : ℝ), 0 < δ ∧ volume ((square ∩ Metric.ball z δ) \ A i) = 0

structure PolygonPartition (A : Cells) : Prop where
  admissible : Admissible A
  finite : polygonal A
  corners : cleanCorners A

/-- Intermediate formulation. Density with exact areas and control of the whole-plane cost. -/
def PolygonalDensity : Prop :=
  ∀ A : Cells, Admissible A → total A ≠ ∞ → ∀ ε : ℝ, 0 < ε →
    ∃ P : Cells, PolygonPartition P ∧ total P ≤ ENNReal.ofReal ((total A).toReal + ε)

end FourEqualAreas
