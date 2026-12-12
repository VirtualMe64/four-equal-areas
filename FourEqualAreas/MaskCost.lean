import FourEqualAreas.PointMask

/-! The localized derivative costs O(1/r) on a disk of area O(r²).
The resulting bound on its integral holds for every subset of the square. -/

noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped Topology ENNReal

namespace FourEqualAreas.Mask

theorem vanish_div {X : Plane → Plane} {z : Plane} (h : z ∉ tsupport X) :
    divergence X z = 0 := by
  have he := notMem_tsupport_iff_eventuallyEq.mp h
  simp [divergence, he.fderiv_eq]

theorem product_bound {X : Plane → Plane} (hx : TestField X) {z : Plane}
    {a : Plane} {r C D : ℝ} (hr : 0 < r) (hu : r ≤ 1)
    (hb : ‖fderiv ℝ (weight a r) z‖ ≤ C/r) (hd : ‖fderiv ℝ X z‖ ≤ D) :
    ‖divergence (fun w => weight a r w • X w) z‖ ≤ 2 * (D+C)/r := by
  refine (divergence_bound _ _).trans ?_
  rw [fderiv_fun_smul ((smooth a r).differentiable le_rfl z) (hx.1.differentiable le_rfl z)]
  have e : ‖weight a r z • fderiv ℝ X z‖ ≤ D/r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (range a r z).1]
    refine (mul_le_of_le_one_left (norm_nonneg _) (range a r z).2).trans ?_
    exact (le_div_iff₀ hr).mpr ((mul_le_of_le_one_right (norm_nonneg _) hu).trans hd)
  have f : ‖(fderiv ℝ (weight a r) z).smulRight (X z)‖ ≤ C/r := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hx.2.2 z)).trans hb
  rw [mul_div_assoc, add_div]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add e f)) (by norm_num)

theorem cost {X : Plane → Plane} (hx : TestField X) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (E : Set Plane), E ⊆ square → ∀ (a : Plane) (r : ℝ), 0 < r → r ≤ 1 →
    ‖∫ z in E, divergence (fun w => weight a r w • X w) z‖ ≤ K*r := by
  obtain ⟨C,hC,hb⟩ := weight_bound
  obtain ⟨D,hd⟩ := square_compact.exists_bound_of_continuousOn
    (hx.1.continuous_fderiv le_rfl).continuousOn
  have hD : 0 ≤ D := (norm_nonneg _).trans (hd (pt 0 0) ((square_iff _).mpr
    ⟨⟨le_rfl,zero_le_one⟩,le_rfl,zero_le_one⟩))
  refine ⟨2*(D+C)*volume.real (ball (0:Plane) 1),by positivity,?_⟩
  intro E hs a r hr hu
  let Y := fun w => weight a r w • X w
  have hv (z : Plane) (hz : z ∉ closedBall a r) : divergence Y z = 0 :=
    vanish_div (fun ht => hz (support a hr (tsupport_smul_subset_left (weight a r) X ht)))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict E) hv,
    Measure.restrict_restrict measurableSet_closedBall]
  have ht : volume (closedBall a r) ≠ ∞ := (isCompact_closedBall a r).measure_lt_top.ne
  have hm : volume (closedBall a r ∩ E) < ∞ :=
    lt_of_le_of_ne le_top (measure_ne_top_of_subset inter_subset_left ht)
  refine (norm_setIntegral_le_of_norm_le_const (C := 2*(D+C)/r) hm
    (fun z hz => product_bound hx hr hu (hb _ _ hr _ hz.1) (hd z (hs hz.2)))).trans ?_
  refine (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left ht) (by positivity)).trans ?_
  rw [area a hr]
  apply le_of_eq
  field_simp

end FourEqualAreas.Mask
