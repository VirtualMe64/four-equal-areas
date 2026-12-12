import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The four equal areas problem

The objective counts each cell's entire perimeter. A shared edge is therefore
counted twice. No topological restrictions are imposed on the competitors.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace FourEqualAreas

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Cells := Fin 4 → Set Plane

def square : Set Plane := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Trace of the Fréchet derivative in the standard orthonormal basis. -/
def divergence (X : Plane → Plane) (x : Plane) : ℝ :=
  ∑ i : Fin 2, (fderiv ℝ X x (EuclideanSpace.single i (1 : ℝ))) i

def TestField (X : Plane → Plane) : Prop :=
  ContDiff ℝ 1 X ∧ HasCompactSupport X ∧ ∀ x, ‖X x‖ ≤ 1

/-- De Giorgi perimeter in the whole plane. The zero field is admissible,
so replacing each real integral by its positive part preserves the supremum.
An unbounded supremum has value ∞. -/
def perimeter (E : Set Plane) : ℝ≥0∞ :=
  ⨆ X : {X : Plane → Plane // TestField X},
    ENNReal.ofReal (∫ x in E, divergence X.val x ∂volume)

theorem perimeter_congr {E F : Set Plane} (h : E =ᵐ[volume] F) :
    perimeter E = perimeter F := by
  unfold perimeter
  exact iSup_congr fun _ => congrArg ENNReal.ofReal (setIntegral_congr_set h)

/-- Lebesgue measurable quarters of the square. Boundaries may be shared or
omitted. Volume is normalized by the Euclidean coordinates. -/
structure Admissible (A : Cells) : Prop where
  measurable : ∀ i, NullMeasurableSet (A i) volume
  contained : ∀ i, A i ⊆ square
  area : ∀ i, volume (A i) = (1 / 4 : ℝ≥0∞)
  overlap : ∀ i j, i ≠ j → volume (A i ∩ A j) = 0
  cover : volume (square \ ⋃ i, A i) = 0

def total (A : Cells) : ℝ≥0∞ := ∑ i, perimeter (A i)

def v : ℝ := Real.pi / 12 - (Real.sqrt 3 - 1) / 4

/-- The proposed sum of the four full perimeters, about 7.95118576956. -/
def target : ℝ := 4 + 2 * Real.sqrt 2 + 4 * Real.sqrt v

def LowerBound : Prop := ∀ A : Cells, Admissible A → ENNReal.ofReal target ≤ total A
def Attained : Prop := ∃ A : Cells, Admissible A ∧ total A = ENNReal.ofReal target

/-- This proposition is the problem. It asks for both sharpness and attainment. -/
def Conjecture : Prop := IsLeast (total '' {A : Cells | Admissible A}) (ENNReal.ofReal target)

theorem conjecture_iff : Conjecture ↔ LowerBound ∧ Attained := by
  constructor
  · intro h
    exact ⟨fun A hA => h.2 ⟨A, hA, rfl⟩, h.1⟩
  · rintro ⟨lb, att⟩
    refine ⟨att, ?_⟩
    rintro _ ⟨A, hA, rfl⟩
    exact lb A hA

end FourEqualAreas
