import FourEqualAreas.ModelLines

/-! # The minimum sum of four full perimeters in the unit square

The finite quadratic model gives the last scalar approximation lemma.
Applying the threshold, rounding, repair and polygonal arguments yields
the lower bound for all admissible partitions and equality for the candidate. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace FourEqualAreas
open Approx

theorem scalar_approximation : ScalarApproximation := by
  intro f hf δ hd
  obtain ⟨D⟩ := taylor_data hf
  have hp := D.pos
  let r := min 1 (δ/(27*D.L))
  have hr : 0 < r := lt_min one_pos (by positivity)
  have hu : r ≤ 1 := min_le_left _ _
  have hδ : 27*D.L*r ≤ δ := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  obtain ⟨N⟩ := finite_net hr
  have hsmall : 3*D.L*r^2 ≤ δ := by
    have he := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr.le hu) hp.le
    linarith only [hδ,he,mul_pos hp hr]
  obtain ⟨P⟩ := residual_envelope (v := D.model N) hd D.smooth
    (fun x hx y hy => (D.residual N hr x hx y hy).trans
      (mul_le_mul_of_nonneg_right hδ dist_nonneg))
  exact ⟨⟨D.model N,D.poly N,fun _ hx => (D.model_error N hx).trans hsmall,P⟩⟩

theorem cover_approximation : CoverApproximation := scalar_approximation.cover

theorem interior_approximation : InteriorApproximation := cover_approximation.interior_bound

theorem polygonal_approximation : PolygonalApproximation := interior_approximation.approximation

theorem polygonal_density : PolygonalDensity := polygonal_approximation.density

/-- The full perimeter sum of every admissible four-color partition
is at least the proposed value. There are no regularity assumptions
beyond those in the statement of admissibility. -/
theorem lower_bound (A : Cells) (ha : Admissible A) :
    ENNReal.ofReal target ≤ total A :=
  conjecture_iff_lower_bound.mp (conjecture_of_density polygonal_density) A ha

/-- The four-arc construction attains the sharp value. -/
theorem candidate_exact : total candidate = ENNReal.ofReal target :=
  candidate_optimal_of_lower_bound lower_bound

/-- The original minimum problem, with all hypotheses discharged. -/
theorem minimum : IsLeast (total '' {A : Cells | Admissible A}) (ENNReal.ofReal target) :=
  conjecture_iff_lower_bound.mpr lower_bound

theorem conjecture : Conjecture := minimum

end FourEqualAreas
