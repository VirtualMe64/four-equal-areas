import FourEqualAreas.Parts
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Test against a regularized negative unit gradient. This recovers
the full integral of the gradient norm from the dual flux bound. -/
noncomputable section
open Set Real MeasureTheory InnerProductSpace
namespace FourEqualAreas.Approx

def grad (f : Plane → ℝ) (z : Plane) := (toDual ℝ Plane).symm (fderiv ℝ f z)
def slope (f : Plane → ℝ) (z : Plane) := ‖fderiv ℝ f z‖

theorem grad_norm (f : Plane → ℝ) (z : Plane) : ‖grad f z‖ = slope f z :=
  (toDual ℝ Plane).symm.norm_map _

theorem grad_self (f : Plane → ℝ) (z : Plane) : fderiv ℝ f z (grad f z) = slope f z ^ 2 := by
  rw [← toDual_symm_apply]
  exact (real_inner_self_eq_norm_sq (grad f z)).trans (congrArg (· ^ 2) (grad_norm f z))

variable {f : Plane → ℝ}

theorem grad_smooth (h : ContDiff ℝ 2 f) : ContDiff ℝ 1 (grad f) :=
  (toDual ℝ Plane).symm.toContinuousLinearEquiv.contDiff.comp
    (h.fderiv_right (show (1:WithTop ℕ∞) + 1 ≤ 2 by norm_num))

theorem reg_lower {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    r ≤ (√(r^2+t^2))⁻¹ * r^2 + t := by
  have hp : 0 < √(r^2+t^2) := by positivity
  have hu : √(r^2+t^2) ≤ r+t := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have hl : r ≤ √(r^2+t^2) := (le_sqrt hr (by positivity)).mpr (by nlinarith)
  rw [← sub_le_iff_le_add,inv_mul_eq_div,le_div_iff₀ hp]
  nlinarith only [mul_le_mul_of_nonneg_left hu hr,mul_le_mul_of_nonneg_left hl ht.le]

theorem slope_test (h : ContDiff ℝ 2 f) (D : Collar) : ∃ X : InteriorTest, ∀ z,
    D.weight z * slope f z ≤ -fderiv ℝ f z (X.val z) + D.d := by
  let a (z : Plane) := √(‖grad f z‖^2 + D.d^2)
  have hd := D.pos
  have ha (z : Plane) : 0 < a z := by unfold a; positivity
  have hs : ContDiff ℝ 1 a :=
    (((grad_smooth h).norm_sq ℝ).add contDiff_const).sqrt (fun z => by positivity)
  let Y (z : Plane) := (a z)⁻¹ • (-grad f z)
  have hy : ContDiff ℝ 1 Y := (hs.inv (fun z => (ha z).ne')).smul (grad_smooth h).neg
  have hn (z) : ‖Y z‖ ≤ 1 := by
    unfold Y
    rw [norm_smul,norm_neg,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (ha z)),inv_mul_le_iff₀ (ha z),
      mul_one]
    exact (le_sqrt (norm_nonneg _) (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))
  let X (z : Plane) := D.weight z • Y z
  have ht : tsupport X ⊆ interior square :=
    (tsupport_smul_subset_left D.weight Y).trans D.weight_support
  have hc : HasCompactSupport X := IsCompact.of_isClosed_subset square_compact
    (isClosed_tsupport X) (ht.trans interior_subset)
  have hx : TestField X := by
    refine ⟨D.weight_smooth.smul hy,hc,fun z => ?_⟩
    unfold X
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (D.weight_range z).1]
    exact mul_le_one₀ (D.weight_range z).2 (norm_nonneg _) (hn z)
  refine ⟨⟨X,hx,ht⟩,fun z => ?_⟩
  change _ ≤ -fderiv ℝ f z (D.weight z • ((a z)⁻¹ • (-grad f z))) + _
  have hr := mul_le_mul_of_nonneg_left (reg_lower (norm_nonneg (grad f z)) hd) (D.weight_range z).1
  rw [mul_add,grad_norm] at hr
  rw [map_smul,map_smul,map_neg,grad_self,smul_eq_mul,smul_eq_mul,mul_neg,mul_neg,neg_neg]
  refine hr.trans (add_le_add ?_ (mul_le_of_le_one_left hd.le (D.weight_range z).2))
  unfold a
  rw [grad_norm]

end FourEqualAreas.Approx
