import FourEqualAreas.CoverReduction

/-! Average the cost of a smooth threshold over the level. The fundamental
theorem of calculus bounds the mass of every transition by one. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal
namespace FourEqualAreas.Approx

def levels := Ioo (0:ℝ) 1
def climb (m : ℕ) (x : ℝ) := smoothTransition (((m:ℝ)+1)*x)
def layer (m : ℕ) (f : Scalar) (t : ℝ) (z : Plane) := climb m (f z-t)

variable (m : ℕ)

theorem climb_smooth : ContDiff ℝ 1 (climb m) := by
  have h : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  exact h.comp (contDiff_const.mul contDiff_id)

theorem climb_mono : Monotone (climb m) := fun _ _ h =>
  smoothTransition.monotone (mul_le_mul_of_nonneg_left h (by positivity))

theorem climb_integral (x : ℝ) :
    (∫ t in levels, deriv (climb m) (x-t)) ≤ 1 := by
  have h (t : ℝ) : HasDerivAt (fun s => -climb m (x-s)) (deriv (climb m) (x-t)) t := by
    have e := (((climb_smooth m).differentiable le_rfl (x-t)).hasDerivAt.comp t
      ((hasDerivAt_id' t).const_sub x)).neg
    rw [mul_neg_one,neg_neg] at e
    exact e
  have hc : Continuous (fun t => deriv (climb m) (x-t)) :=
    ((climb_smooth m).continuous_deriv le_rfl).comp (continuous_const.sub continuous_id)
  rw [levels,setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (hc.intervalIntegrable _ _)]
  have hn : 0 ≤ climb m (x-1) := smoothTransition.nonneg _
  have hu : climb m (x-0) ≤ 1 := smoothTransition.le_one _
  linarith only [hn,hu]

variable {f : Scalar} (hf : ContDiff ℝ 1 f)
include hf

theorem layer_soft (t : ℝ) : Soft (layer m f t) :=
  ⟨(climb_smooth m).comp (hf.sub contDiff_const),
    fun _ => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩⟩

theorem layer_slope (t : ℝ) (z : Plane) :
    slope (layer m f t) z = deriv (climb m) (f z-t) * slope f z := by
  have h : HasFDerivAt (fun y => f y - t) (fderiv ℝ f z) z :=
    (hf.differentiable le_rfl z).hasFDerivAt.sub_const t
  have he := ((climb_smooth m).differentiable le_rfl (f z-t)).hasDerivAt.comp_hasFDerivAt z h
  change ‖fderiv ℝ (climb m ∘ fun y => f y - t) z‖ = _
  rw [he.fderiv,norm_smul,Real.norm_eq_abs,abs_of_nonneg (climb_mono m).deriv_nonneg]
  rfl

theorem layer_continuous :
    Continuous (Function.uncurry (fun t z => slope (layer m f t) z)) := by
  simp only [layer_slope m hf]
  exact (((climb_smooth m).continuous_deriv le_rfl).comp
    ((hf.continuous.comp continuous_snd).sub continuous_fst)).mul
      ((slope_continuous hf).comp continuous_snd)

theorem layer_measurable : Measurable (fun t => ENNReal.ofReal (energy (layer m f t))) :=
  ENNReal.continuous_ofReal.measurable.comp
    ((layer_continuous m hf).stronglyMeasurable.integral_prod_right
      (ν := volume.restrict square)).measurable

theorem layer_cost :
    (∫⁻ t in levels, ENNReal.ofReal (energy (layer m f t))) ≤ ENNReal.ofReal (energy f) := by
  let g := fun t z => slope (layer m f t) z
  have hi : Integrable (Function.uncurry g) ((volume.restrict levels).prod
      (volume.restrict square)) := by
    rw [Measure.prod_restrict]
    exact ((layer_continuous m hf).continuousOn.integrableOn_compact
      (isCompact_Icc.prod square_compact)).mono_set (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have he : IntegrableOn (fun t => energy (layer m f t)) levels volume := hi.integral_prod_left
  rw [← ofReal_integral_eq_lintegral_ofReal he (Eventually.of_forall fun t => energy_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  change (∫ t in levels, ∫ z in square, g t z) ≤ _
  rw [integral_integral_swap hi]
  refine integral_mono hi.integral_prod_right
    (inside_integrable (slope_continuous hf) (Subset.refl square)) (fun z => ?_)
  change (∫ t in levels, slope (layer m f t) z) ≤ slope f z
  simp_rw [layer_slope m hf,integral_mul_const]
  exact mul_le_of_le_one_left (norm_nonneg _) (climb_integral m (f z))

end FourEqualAreas.Approx
