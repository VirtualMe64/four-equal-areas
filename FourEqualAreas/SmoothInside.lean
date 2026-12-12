import FourEqualAreas.Inset
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! Smooth a function at scale d after moving the evaluation point
away from the four sides. Each positive kernel sample lies inside. -/
noncomputable section
open Set MeasureTheory Metric Real ContinuousLinearMap
open scoped Convolution ContDiff
namespace FourEqualAreas.Collar

variable (D : Collar)

def ratio := 1 - 2*D.d
def center (z : Plane) := D.ratio • z + pt D.d D.d
def kernel : ContDiffBump (0 : Plane) := ⟨D.d/2,D.d,half_pos D.pos,half_lt_self D.pos⟩
def density := D.kernel.normed volume
def smoothValue (f : Plane → ℝ) (z : Plane) :=
  (D.density ⋆[lsmul ℝ ℝ, volume] f) (D.center z)

theorem ratio_pos : 0 < D.ratio := by unfold ratio; linarith only [D.small]

theorem center_coord (z : Plane) (i : Fin 2) : D.center z i = D.ratio * z i + D.d := by
  fin_cases i <;> rfl

theorem displacement {z : Plane} (h : z ∈ square) : dist (D.center z) z ≤ 2*D.d := by
  have hd := D.pos
  have hu (i : Fin 2) : |(D.center z - z) i| ≤ D.d := by
    rw [PiLp.sub_apply,D.center_coord,ratio,abs_le]
    constructor <;> nlinarith only [hd,(h i).1,(h i).2]
  rw [dist_eq_norm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs]
  nlinarith only [pow_le_pow_left₀ (abs_nonneg _) (hu 0) 2,
    pow_le_pow_left₀ (abs_nonneg _) (hu 1) 2,sq_nonneg D.d]

theorem density_small {y : Plane} (h : D.density y ≠ 0) : ‖y‖ < D.d := by
  have he : y ∈ Function.support D.density := h
  rw [density,D.kernel.support_normed_eq,mem_ball,dist_zero_right] at he
  exact he

theorem inside {z y : Plane} (hz : z ∈ square) (hy : D.density y ≠ 0) :
    D.center z - y ∈ interior square := by
  have h (i : Fin 2) : (D.center z - y) i ∈ Ioo (0:ℝ) 1 := by
    have hu := (PiLp.norm_apply_le y i).trans_lt (D.density_small hy)
    rw [Real.norm_eq_abs,abs_lt] at hu
    rw [PiLp.sub_apply,D.center_coord]
    have h₀ := mul_nonneg D.ratio_pos.le (hz i).1
    have h₁ := mul_le_of_le_one_right D.ratio_pos.le (hz i).2
    have he : D.ratio = 1-2*D.d := rfl
    constructor <;> linarith only [hu.1,hu.2,h₀,h₁,he]
  apply deep_interior
  exact lt_min (lt_min (h 0).1 (sub_pos.mpr (h 0).2)) (lt_min (h 1).1 (sub_pos.mpr (h 1).2))

theorem formula (f : Plane → ℝ) (z : Plane) :
    D.smoothValue f z = ∫ y, D.density y * f (D.center z - y) := rfl

theorem regular {f : Plane → ℝ} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (D.smoothValue f) := by
  have h : ContDiff ℝ ∞ (D.density ⋆[lsmul ℝ ℝ, volume] f) :=
    D.kernel.hasCompactSupport_normed.contDiff_convolution_left _ D.kernel.contDiff_normed hf
  exact h.comp ((contDiff_const.smul contDiff_id).add contDiff_const)

theorem samples_integrable {f : Plane → ℝ} (hm : Measurable f)
    (hu : ∀ x, f x ∈ Icc (0:ℝ) 1) (z : Plane) :
    Integrable (fun y => D.density y * f (D.center z - y)) volume := by
  simp_rw [mul_comm (D.density _)]
  have h : Measurable (fun y => f (D.center z - y)) :=
    hm.comp (measurable_const.sub measurable_id)
  exact D.kernel.integrable_normed.bdd_mul h.aestronglyMeasurable
    ⟨1,fun _ => by rw [Real.norm_eq_abs,abs_of_nonneg (hu _).1]; exact (hu _).2⟩

theorem range_value {f : Plane → ℝ} (hm : Measurable f) (hu : ∀ x, f x ∈ Icc (0:ℝ) 1)
    (z : Plane) : D.smoothValue f z ∈ Icc (0:ℝ) 1 := by
  rw [D.formula]
  refine ⟨integral_nonneg fun y => mul_nonneg (D.kernel.nonneg_normed _) (hu _).1,?_⟩
  exact (integral_mono (D.samples_integrable hm hu z) D.kernel.integrable_normed
    (fun y => mul_le_of_le_one_right (D.kernel.nonneg_normed _) (hu _).2)).trans_eq
    D.kernel.integral_normed

end FourEqualAreas.Collar
