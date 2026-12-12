import FourEqualAreas.Minimum

/-! Read this statement independently of the project's definitions.
The proof connects the expanded formulation to the checked results. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Statement

abbrev Point := EuclideanSpace ℝ (Fin 2)

theorem square_four_equal_areas :
    let Q : Set Point := {x | ∀ j, x j ∈ Icc (0 : ℝ) 1}
    let admissible := fun A : Fin 4 → Set Point =>
      (∀ i, NullMeasurableSet (A i) volume) ∧
      (∀ i, A i ⊆ Q) ∧
      (∀ i, volume (A i) = (1 / 4 : ℝ≥0∞)) ∧
      (∀ i j, i ≠ j → volume (A i ∩ A j) = 0) ∧
      volume (Q \ ⋃ i, A i) = 0
    let P := fun E : Set Point =>
      ⨆ X : {X : Point → Point // ContDiff ℝ 1 X ∧ HasCompactSupport X ∧ ∀ x, ‖X x‖ ≤ 1},
        ENNReal.ofReal (∫ x in E,
          ∑ j : Fin 2, (fderiv ℝ X.val x (EuclideanSpace.single j (1 : ℝ))) j ∂volume)
    let value := ENNReal.ofReal
      (4 + 2 * Real.sqrt 2 + 4 * Real.sqrt (Real.pi / 12 - (Real.sqrt 3 - 1) / 4))
    (∀ A, admissible A → value ≤ ∑ i, P (A i)) ∧
      ∃ A, admissible A ∧ ∑ i, P (A i) = value := by
  intro Q admissible P value
  constructor
  · rintro A ⟨hm,hs,hv,ho,hc⟩
    exact FourEqualAreas.lower_bound A ⟨hm,hs,hv,ho,hc⟩
  · have h := FourEqualAreas.candidate_admissible
    exact ⟨FourEqualAreas.candidate,⟨h.measurable,h.contained,h.area,h.overlap,h.cover⟩,
      FourEqualAreas.candidate_exact⟩

#print axioms square_four_equal_areas

end Statement
