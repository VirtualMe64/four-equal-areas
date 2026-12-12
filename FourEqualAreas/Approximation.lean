import FourEqualAreas.ExactAreas

/-! Reduce the minimum problem to polygonal approximation with
vanishing area errors. Only an upper estimate on cost is required. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FourEqualAreas
open Repair

/-- Approximation needed for the general lower bound. There are no requirements
on corner labels, connected components, or exact areas of the approximants. -/
def PolygonalApproximation : Prop :=
  ∀ A : Cells, Admissible A → total A ≠ ∞ → ∀ ε : ℝ, 0 < ε →
    ∃ P : Cells, Tiling P ∧ polygonal P ∧ (∀ i, |volume.real (P i) - 1/4| ≤ ε) ∧
      total P ≤ total A + ENNReal.ofReal ε

theorem PolygonalApproximation.density (h : PolygonalApproximation) : PolygonalDensity := by
  intro A ha hf ε he
  have h₁ := half_pos he
  have h₂ := half_pos h₁
  obtain ⟨δ,hd,hfix⟩ := exact_areas _ h₂
  obtain ⟨P,ht,hp,hv,hc⟩ := h A ha hf _ (lt_min hd h₁)
  obtain ⟨Q,hQ,hq,hc'⟩ := hfix ht hp (fun i => (hv i).trans (min_le_left _ _))
  obtain ⟨R,hR,hr⟩ := hq.clean hQ _ h₂
  have h' := hc.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (min_le_right δ (ε/2))))
  refine ⟨R,hR,hr.trans ((add_le_add (hc'.trans (add_le_add h' le_rfl)) le_rfl).trans ?_)⟩
  rw [add_assoc,← ENNReal.ofReal_add h₂.le h₂.le,add_halves,
    add_assoc,← ENNReal.ofReal_add h₁.le h₁.le,add_halves,
    ENNReal.ofReal_add ENNReal.toReal_nonneg he.le,ENNReal.ofReal_toReal hf]

theorem density_iff_approximation : PolygonalDensity ↔ PolygonalApproximation := by
  refine ⟨fun h A ha hf ε he => ?_,PolygonalApproximation.density⟩
  obtain ⟨P,hP,hc⟩ := h A ha hf ε he
  refine ⟨P,hP.admissible.tiling,hP.finite,fun i => ?_,?_⟩
  · rw [hP.admissible.quarter,sub_self,abs_zero]
    exact he.le
  · rwa [ENNReal.ofReal_add ENNReal.toReal_nonneg he.le,ENNReal.ofReal_toReal hf] at hc

/-- The only open hypothesis here is polygonal approximation with small
errors in the four areas and no corner restriction. -/
theorem conjecture_of_approximation (h : PolygonalApproximation) : Conjecture :=
  conjecture_of_density h.density

end FourEqualAreas
