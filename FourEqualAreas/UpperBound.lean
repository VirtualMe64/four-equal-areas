import FourEqualAreas.Assembly

/-! The upper bound uses the whole-plane variational definition of perimeter.
No regularity theorem for sets of finite perimeter is needed for this direction. -/

noncomputable section
open MeasureTheory Real Set
open scoped ENNReal

namespace FourEqualAreas

theorem perimeter_le_of_flux {E : Set Plane} {r : ℝ} (h : ∀ F : FluxField, F.flux E ≤ r) :
    perimeter E ≤ ENNReal.ofReal r := by
  refine iSup_le fun X => ENNReal.ofReal_le_ofReal ?_
  rw [← FluxField.flux_test X.val X.property]
  exact h _

def capCost : ℝ := 2 * edge + 2 * (radius * α)
def residualCost : ℝ := gap + 2 * (1-edge) + 2 * (radius * α)

theorem cap_perimeters :
    perimeter (candidate 0) ≤ ENNReal.ofReal capCost ∧
    perimeter (candidate 2) ≤ ENNReal.ofReal capCost := by
  refine ⟨perimeter_le_of_flux FluxField.flux_cap_le, perimeter_le_of_flux ?_⟩
  intro F
  rw [upper_turn, F.flux_turn]
  exact F.rotate.flux_cap_le

theorem residual_perimeters :
    perimeter (candidate 1) ≤ ENNReal.ofReal residualCost ∧
    perimeter (candidate 3) ≤ ENNReal.ofReal residualCost := by
  have h : candidate 3 =ᵐ[volume] mirror ⁻¹' candidate 1 := by
    rw [residual_mirror]
    exact diff_ae_eq_self.mpr (measure_mono_null inter_subset_right diag_null)
  rw [perimeter_congr h]
  refine ⟨perimeter_le_of_flux FluxField.flux_residual_le, perimeter_le_of_flux ?_⟩
  intro F
  rw [F.flux_swap]
  exact F.swap.flux_residual_le

/-- The concrete four equal areas give the claimed upper bound. -/
theorem candidate_upper_bound : total candidate ≤ ENNReal.ofReal target := by
  have hp := mul_pos radius_pos alpha_pos
  have hc : 0 ≤ capCost := by unfold capCost; linarith only [edge_pos, hp]
  have hr : 0 ≤ residualCost := by unfold residualCost; linarith only [gap_pos, edge_lt_one, hp]
  rw [total, Fin.sum_univ_four]
  refine (add_le_add (add_le_add (add_le_add cap_perimeters.1 residual_perimeters.1)
    cap_perimeters.2) residual_perimeters.2).trans ?_
  rw [← ENNReal.ofReal_add hc hr, ← ENNReal.ofReal_add (add_nonneg hc hr) hc,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hc hr) hc) hr, ← counted_length]
  apply le_of_eq
  congr 1
  unfold capCost residualCost cutLength
  ring

theorem candidate_beats_eight : total candidate < 8 := by
  have h := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 8)).mpr target_lt_eight
  exact candidate_upper_bound.trans_lt (by simpa using h)

theorem candidate_optimal_of_lower_bound (lb : LowerBound) :
    total candidate = ENNReal.ofReal target :=
  le_antisymm candidate_upper_bound (lb candidate candidate_admissible)

/-- The entire remaining problem is the universal lower bound. -/
theorem conjecture_iff_lower_bound : Conjecture ↔ LowerBound := by
  rw [conjecture_iff]
  exact ⟨And.left, fun lb =>
    ⟨lb, candidate, candidate_admissible, candidate_optimal_of_lower_bound lb⟩⟩

end FourEqualAreas
