import FourEqualAreas.PathData
import FourEqualAreas.UpperBound

/-! Two open geometric propositions. They separate the approximation issue
from constructing finite planar data and accounting for the outer boundary.
Neither proposition is declared as an axiom. -/

noncomputable section
open Real Set MeasureTheory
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

/-- Open step 1. Density with exact areas and control of the whole-plane cost. -/
def PolygonalDensity : Prop :=
  ∀ A : Cells, Admissible A → total A ≠ ∞ → ∀ ε : ℝ, 0 < ε →
    ∃ P : Cells, PolygonPartition P ∧ total P ≤ ENNReal.ofReal ((total A).toReal + ε)

/-- The starting components and measured lengths must belong to this partition.
Matching the interior perimeters includes additivity over these components. -/
structure Realization (A : Cells) where
  data : Lower.PathData
  part : ∀ i, Fin (data.C i).n → Set Plane
  measurable : ∀ i j, MeasurableSet (part i j)
  size : ∀ i j, volume (part i j) = ENNReal.ofReal ((data.C i).size j)
  cover : ∀ i, (⋃ j, part i j) =ᵐ[volume] A i
  disjoint : ∀ i j k, j ≠ k → volume (part i j ∩ part i k) = 0
  lengths : ∀ i j, relative (part i j) = ENNReal.ofReal (data.components.perim i j)
  budget : data.B = ∑ i, ∑ j, data.components.perim i j
  additive : ∀ i, (∑ j, relative (part i j)) = relative (A i)

/-- Open step 2. Planar path extraction and outer boundary accounting. -/
def PolygonalGeometry : Prop :=
  ∀ A : Cells, PolygonPartition A →
    Nonempty (Realization A) ∧ 4 + relativeSum A ≤ total A

theorem Realization.relative_bound {A : Cells} (R : Realization A) :
    ENNReal.ofReal (target - 4) ≤ relativeSum A := by
  have he : target - 4 ≤ R.data.B := by linarith only [R.data.lower_bound]
  rw [R.budget] at he
  have hn (i : Fin 4) (j : Fin (R.data.C i).n) : 0 ≤ R.data.components.perim i j :=
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (R.data.components.piece i j)
  refine (ENNReal.ofReal_le_ofReal he).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hn i j))]
  apply Finset.sum_le_sum
  intro i _
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hn i j), ← R.additive i]
  exact le_of_eq (Finset.sum_congr rfl fun j _ => (R.lengths i j).symm)

theorem polygonal_bound (hg : PolygonalGeometry) {A : Cells} (ha : PolygonPartition A) :
    ENNReal.ofReal target ≤ total A := by
  obtain ⟨⟨R⟩, hb⟩ := hg A ha
  have hp : 0 ≤ target - 4 := by linarith only [target_bounds.1]
  have h := add_le_add_right R.relative_bound (4 : ℝ≥0∞)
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
