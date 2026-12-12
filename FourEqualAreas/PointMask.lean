import FourEqualAreas.Outside

/-! Cutting a smooth field off at one point has arbitrarily small flux cost.
This file bounds the derivative of a rescaled bump and the area of its support. -/

noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped Topology ENNReal

namespace FourEqualAreas.Mask

def bump : ContDiffBump (0 : Plane) := ⟨1/2,1,by norm_num,by norm_num⟩
def zoom (a : Plane) (r : ℝ) (z : Plane) := r⁻¹ • (z-a)
def weight (a : Plane) (r : ℝ) := bump ∘ zoom a r

theorem zoom_smooth (a : Plane) (r : ℝ) : ContDiff ℝ 1 (zoom a r) :=
  contDiff_const.smul (contDiff_id.sub contDiff_const)

theorem smooth (a : Plane) (r : ℝ) : ContDiff ℝ 1 (weight a r) :=
  (bump.contDiff (n := 1)).comp (zoom_smooth _ _)

theorem range (a : Plane) (r : ℝ) (z : Plane) : weight a r z ∈ Icc (0:ℝ) 1 :=
  ⟨bump.nonneg, bump.le_one⟩

theorem at_center (a : Plane) (r : ℝ) : weight a r =ᶠ[𝓝 a] 1 := by
  have h : Tendsto (zoom a r) (𝓝 a) (𝓝 0) := by
    simpa [zoom] using (zoom_smooth a r).continuous.continuousAt (x := a) |>.tendsto
  exact bump.eventuallyEq_one.comp_tendsto h

theorem zoom_norm (a z : Plane) {r : ℝ} (hr : 0 < r) :
    ‖zoom a r z‖ = dist z a / r := by
  rw [zoom, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), dist_eq_norm,
    div_eq_inv_mul]

theorem support (a : Plane) {r : ℝ} (hr : 0 < r) :
    tsupport (weight a r) ⊆ closedBall a r := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  by_contra hn
  apply hz
  apply bump.zero_of_le_dist
  change 1 ≤ dist (zoom a r z) 0
  rw [dist_zero_right, zoom_norm _ _ hr, le_div_iff₀ hr, one_mul]
  exact (not_le.mp (mt mem_closedBall.mpr hn)).le

theorem zoom_deriv (a z : Plane) {r : ℝ} (hr : 0 < r) :
    ‖fderiv ℝ (zoom a r) z‖ ≤ r⁻¹ := by
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const a).const_smul r⁻¹
  change HasFDerivAt (zoom a r) _ z at hd
  rw [hd.fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  simp

theorem weight_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Plane) (r : ℝ), 0 < r → ∀ z ∈ closedBall a r,
      ‖fderiv ℝ (weight a r) z‖ ≤ C / r := by
  have h : ContDiff ℝ 1 bump := bump.contDiff (n := 1)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Plane) 1).exists_bound_of_continuousOn
    (h.continuous_fderiv le_rfl).continuousOn
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self zero_le_one))
  refine ⟨C,hc,?_⟩
  intro a r hr z hz
  have he : zoom a r z ∈ closedBall 0 1 := by
    rw [mem_closedBall, dist_zero_right, zoom_norm _ _ hr, div_le_iff₀ hr, one_mul]
    exact mem_closedBall.mp hz
  unfold weight
  rw [fderiv_comp z (h.differentiable le_rfl _) ((zoom_smooth a r).differentiable le_rfl z),
    div_eq_mul_inv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hC _ he) (zoom_deriv _ _ hr) (norm_nonneg _) hc)

theorem divergence_bound (X : Plane → Plane) (z : Plane) :
    ‖divergence X z‖ ≤ 2*‖fderiv ℝ X z‖ := by
  have h (i : Fin 2) : ‖fderiv ℝ X z (EuclideanSpace.single i 1) i‖ ≤ ‖fderiv ℝ X z‖ := by
    apply (PiLp.norm_apply_le _ _).trans
    simpa using (fderiv ℝ X z).le_opNorm (EuclideanSpace.single i 1)
  rw [divergence, Fin.sum_univ_two, two_mul]
  exact (norm_add_le _ _).trans (add_le_add (h 0) (h 1))

theorem area (a : Plane) {r : ℝ} (hr : 0 < r) :
    volume.real (closedBall a r) = r^2 * volume.real (ball (0:Plane) 1) := by
  rw [Measure.real_def, Measure.addHaar_closedBall volume a hr.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [Plane, Measure.real_def]

end FourEqualAreas.Mask
