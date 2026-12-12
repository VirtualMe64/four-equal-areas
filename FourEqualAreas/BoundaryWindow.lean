import FourEqualAreas.Refill
import FourEqualAreas.Outside

/-! An interior cutoff whose derivative is bounded by a nonnegative
continuous weight of integral exactly four. This controls the full
boundary contribution simultaneously for all colors. -/
noncomputable section
open Real Set MeasureTheory
namespace FourEqualAreas.Collar
variable (D : Collar)

def rise (t : ℝ) := smoothTransition ((t-D.d)/D.d)
def window (t : ℝ) := D.rise t * D.rise (1-t)
def variation (t : ℝ) := deriv D.rise t + deriv D.rise (1-t)

theorem rise_smooth : ContDiff ℝ 1 D.rise := by
  have h : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  exact h.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem rise_mono : Monotone D.rise := fun _ _ h =>
  smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub h le_rfl) D.pos.le)

theorem rise_range (x : ℝ) : D.rise x ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem rise_low {x : ℝ} (h : x ≤ D.d) : D.rise x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) D.pos.le)

theorem rise_high {x : ℝ} (h : 2*D.d ≤ x) : D.rise x = 1 :=
  smoothTransition.one_of_one_le (by rw [le_div_iff₀ D.pos]; linarith)

theorem window_range (x : ℝ) : D.window x ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (D.rise_range x).1 (D.rise_range _).1,
    mul_le_one₀ (D.rise_range _).2 (D.rise_range _).1 (D.rise_range _).2⟩

theorem window_smooth : ContDiff ℝ 1 D.window :=
  D.rise_smooth.mul (D.rise_smooth.comp (contDiff_const.sub contDiff_id))

theorem reflected (x : ℝ) :
    HasDerivAt (fun t => D.rise (1-t)) (-deriv D.rise (1-x)) x := by
  have h := (D.rise_smooth.differentiable le_rfl (1-x)).hasDerivAt.comp x
    ((hasDerivAt_id' x).const_sub 1)
  rw [mul_neg_one] at h
  exact h

theorem variation_continuous : Continuous D.variation := by
  have h := D.rise_smooth.continuous_deriv le_rfl
  exact h.add (h.comp (continuous_const.sub continuous_id))

theorem window_deriv (x : ℝ) : |deriv D.window x| ≤ D.variation x := by
  have h := (D.rise_smooth.differentiable le_rfl x).hasDerivAt.fun_mul (D.reflected x)
  have ha : 0 ≤ deriv D.rise x := D.rise_mono.deriv_nonneg
  have hb : 0 ≤ deriv D.rise (1-x) := D.rise_mono.deriv_nonneg
  unfold window
  rw [h.deriv]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg ha,abs_of_nonneg (D.rise_range _).1]
    exact mul_le_of_le_one_right ha (D.rise_range _).2
  · rw [abs_mul,abs_neg,abs_of_nonneg hb,abs_of_nonneg (D.rise_range _).1]
    exact mul_le_of_le_one_left hb (D.rise_range _).2

theorem variation_integral : (∫ x in Icc (0:ℝ) 1, D.variation x) = 2 := by
  have hf (x) : HasDerivAt (fun t => D.rise t - D.rise (1-t)) (D.variation x) x := by
    rw [variation,← sub_neg_eq_add]
    exact (D.rise_smooth.differentiable le_rfl x).hasDerivAt.sub (D.reflected x)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
      (D.variation_continuous.intervalIntegrable _ _)]
  rw [sub_self,sub_zero,D.rise_low D.pos.le,D.rise_high (by linarith [D.small])]
  norm_num

def cost (z : Plane) := D.variation (z 0) + D.variation (z 1)

theorem continuous_cost : Continuous D.cost :=
  (D.variation_continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).add
    (D.variation_continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))

theorem cost_nonneg (z : Plane) : 0 ≤ D.cost z :=
  add_nonneg ((abs_nonneg _).trans (D.window_deriv _)) ((abs_nonneg _).trans (D.window_deriv _))

theorem product_integral (f g : ℝ → ℝ) :
    (∫ z in square, f (z 0)*g (z 1)) =
      (∫ t in Icc (0:ℝ) 1, f t) * (∫ t in Icc (0:ℝ) 1, g t) := by
  have he : square = coords ⁻¹' ((Icc 0 1) ×ˢ (Icc 0 1)) := Set.ext square_iff
  rw [he,← setIntegral_prod_mul (μ := volume) (ν := volume)]
  exact coords_preserving.setIntegral_preimage_emb coords.measurableEmbedding (fun p => f p.1 * g p.2) _

theorem cost_integral : (∫ z in square, D.cost z) = 4 := by
  have h (i : Fin 2) := inside_integrable (D.variation_continuous.comp
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i)) (Subset.refl square)
  have ha := product_integral D.variation (fun _ => 1)
  have hb := product_integral (fun _ => 1) D.variation
  simp only [one_mul,mul_one,D.variation_integral,setIntegral_const,smul_eq_mul,
    Measure.real_def,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,ENNReal.toReal_one] at ha hb
  unfold cost
  rw [integral_add (inside_integrable (show Continuous (fun z : Plane => D.variation (z 0)) from
    (D.variation_continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0))) (Subset.refl square))
    (show IntegrableOn (fun z : Plane => D.variation (z 1)) square volume from h 1)]
  change (∫ z in square, D.variation (z 0)) + (∫ z in square, D.variation (z 1)) = _
  rw [ha,hb]
  norm_num

end FourEqualAreas.Collar
