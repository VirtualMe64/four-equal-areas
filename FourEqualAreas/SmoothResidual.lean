import FourEqualAreas.ScalarReduction

/-! A function differing from a smooth one by a small Lipschitz error
has smooth approximants from below. Extend the error, convolve it, and
subtract a uniform error bound. -/
noncomputable section
open Real Set Metric MeasureTheory Filter ContinuousLinearMap
open scoped Topology Convolution NNReal
namespace FourEqualAreas.Approx

def blur (D : Collar) (g : Scalar) := D.density ⋆[lsmul ℝ ℝ, volume] g

variable {g : Scalar} {K : ℝ≥0} (hg : LipschitzWith K g)
include hg

theorem blur_smooth (D : Collar) : ContDiff ℝ 1 (blur D g) :=
  D.kernel.hasCompactSupport_normed.contDiff_convolution_left _ D.kernel.contDiff_normed
    hg.continuous.locallyIntegrable

theorem blur_close (D : Collar) (x : Plane) : |blur D g x - g x| ≤ K * D.d := by
  rw [← Real.dist_eq]
  refine ContDiffBump.dist_normed_convolution_le (φ := D.kernel)
    (μ := volume) hg.continuous.aestronglyMeasurable (fun y hy => ?_)
  exact (hg.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le K.coe_nonneg)

theorem blur_lipschitz (D : Collar) : LipschitzWith K (blur D g) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have hi (z : Plane) : Integrable (fun t => D.density t * g (z-t)) volume := by
    have hc : Continuous (fun t => D.density t * g (z-t)) :=
      D.kernel.continuous_normed.mul (hg.continuous.comp (continuous_const.sub continuous_id))
    exact hc.integrable_of_hasCompactSupport (D.kernel.hasCompactSupport_normed.mul_right
      (f' := fun t => g (z-t)))
  rw [dist_eq_norm]
  change ‖(∫ t, D.density t * g (x-t)) - (∫ t, D.density t * g (y-t))‖ ≤ _
  rw [← integral_sub (hi x) (hi y)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h' : Integrable (fun t => D.density t * (K*dist x y)) volume :=
    D.kernel.integrable_normed.mul_const _
  refine (integral_mono ((hi x).sub (hi y)).norm h' ?_).trans_eq ?_
  · intro t
    change ‖D.density t * g (x-t) - D.density t * g (y-t)‖ ≤ _
    rw [← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ D.density t from D.kernel.nonneg_normed _)]
    apply mul_le_mul_of_nonneg_left _ (D.kernel.nonneg_normed _)
    rw [← dist_eq_norm]
    simpa only [dist_sub_right] using hg.dist_le_mul (x-t) (y-t)
  · rw [integral_mul_const,Collar.density,D.kernel.integral_normed,one_mul]

omit hg in
theorem energy_perturb {f g : Scalar} (hf : ContDiff ℝ 1 f) (hs : ContDiff ℝ 1 g)
    (hl : LipschitzWith K g) (a : ℝ) :
    energy (fun z => f z + g z - a) ≤ energy f + K := by
  have hi := inside_integrable (slope_continuous hf) (Subset.refl square)
  have hj : IntegrableOn (fun _ => (K:ℝ)) square volume := integrableOn_const
    square_compact.measure_lt_top.ne
  have ht : ContDiff ℝ 1 (fun z => f z + g z - a) := (hf.add hs).sub contDiff_const
  refine (integral_mono (inside_integrable (slope_continuous ht) (Subset.refl square))
    (hi.add hj) ?_).trans_eq ?_
  · intro z
    change ‖fderiv ℝ (fun z => f z + g z - a) z‖ ≤ ‖fderiv ℝ f z‖ + ↑K
    rw [fderiv_sub_const,fderiv_fun_add (hf.differentiable le_rfl z) (hs.differentiable le_rfl z)]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_fderiv_le_of_lipschitz ℝ hl))
  · change (∫ z in square, slope f z + (K:ℝ)) = _
    rw [integral_add hi hj,setIntegral_const,Measure.real_def,square_volume,
      ENNReal.toReal_one,one_smul]
    rfl

end FourEqualAreas.Approx
