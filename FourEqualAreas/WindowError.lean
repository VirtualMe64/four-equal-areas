import FourEqualAreas.WindowField

/-! Integral form of the cutoff estimate. The term depending on a
particular test field tends to zero with the collar width. -/
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace FourEqualAreas
open Repair

theorem Repair.Tiling.integral_sum {A : Cells} (h : Tiling A) {f : Plane → ℝ}
    (hf : Continuous f) : (∑ i, ∫ z in A i, f z) = ∫ z in square, f z := by
  have hs : (⋃ i, A i) ⊆ square := iUnion_subset h.contained
  have he : square =ᵐ[volume] ⋃ i, A i :=
    ae_eq_set.mpr ⟨h.cover,by rw [diff_eq_empty.mpr hs,measure_empty]⟩
  have hu := integral_iUnion_ae h.measurable (fun i j hn => h.overlap i j hn)
    (inside_integrable hf hs)
  rw [tsum_fintype] at hu
  rw [setIntegral_congr_set he,hu]

namespace Collar
variable (D : Collar)

def whole : Tile := ⟨0,0,1,zero_lt_one,le_rfl,le_rfl,by norm_num,by norm_num⟩

theorem whole_region : whole.region = square := by
  ext z
  simp only [whole,Tile.region,rect,mem_setOf_eq,zero_add,square_iff]

theorem core_one {z : Plane} (h : z ∈ whole.core D.d) : D.weight z = 1 := by
  have he (x : ℝ) (hx : x ∈ Icc (0+2*D.d) (0+1-2*D.d)) : D.window x = 1 := by
    rw [window,D.rise_high (by linarith only [hx.1]),D.rise_high (by linarith only [hx.2]),one_mul]
  exact (congrArg₂ (· * ·) (he _ h.1) (he _ h.2)).trans (one_mul _)

theorem discarded {E : Set Plane} (he : E ⊆ square) {f : Plane → ℝ}
    (hf : Continuous f) {M : ℝ} (hm : 0 ≤ M) (hb : ∀ z ∈ square, ‖f z‖ ≤ M) :
    (∫ z in E, f z) ≤ (∫ z in E, D.weight z * f z) + 8*M*D.d := by
  let g (z : Plane) := f z - D.weight z * f z
  have hz (z) (h : z ∉ (whole.core D.d)ᶜ) : g z = 0 := by
    simp only [g,D.core_one (notMem_compl_iff.mp h),one_mul,sub_self]
  have hc : MeasurableSet (whole.core D.d) := (rect_closed _ _ _ _).measurableSet
  rw [← sub_le_iff_le_add',← integral_sub (inside_integrable hf he)
    (inside_integrable (D.weight_smooth.continuous.mul hf) he),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict E) hz,
    Measure.restrict_restrict hc.compl]
  have hs : (whole.core D.d)ᶜ ∩ E ⊆ whole.region \ whole.core D.d := by
    rw [whole_region]
    exact fun _ h => ⟨he h.2,h.1⟩
  have ht : volume (whole.region \ whole.core D.d) ≠ ∞ := finite_area (diff_subset.trans whole.inside)
  have hv := (measureReal_mono hs ht).trans (whole.strip_area D.pos
    (by change 4*D.d ≤ 1; linarith only [D.small]))
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := M)
    (lt_of_le_of_ne le_top (measure_ne_top_of_subset hs ht)) ?_).trans ?_
  · intro z h
    change ‖f z - D.weight z * f z‖ ≤ M
    rw [← one_sub_mul,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (D.weight_range _).2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (D.weight_range _).1)).trans
      (hb _ (he h.2))
  · refine (mul_le_mul_of_nonneg_left hv hm).trans_eq ?_
    change M*(8*1*D.d) = _
    ring

theorem flux_estimate {E : Set Plane} (he : E ⊆ square) (X : FullTest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Collar, (∫ z in E, divergence X.val z) ≤
      (∫ z in E, divergence (D.restrictField X).val z) + (∫ z in E, D.cost z) + C*D.d := by
  have hf := continuous_div X.property
  obtain ⟨M,hb⟩ := square_compact.exists_bound_of_continuousOn hf.continuousOn
  have hm : 0 ≤ M := (norm_nonneg _).trans (hb (pt 0 0)
    ((square_iff _).mpr ⟨⟨le_rfl,zero_le_one⟩,le_rfl,zero_le_one⟩))
  refine ⟨8*M,by positivity,fun D => (D.discarded he hf hm hb).trans (add_le_add ?_ le_rfl)⟩
  have hy := inside_integrable (continuous_div (D.restrictField X).property.1) he
  have hc := inside_integrable D.continuous_cost he
  rw [← integral_add hy hc]
  exact integral_mono (inside_integrable (D.weight_smooth.continuous.mul hf) he)
    (hy.add hc) (D.div_loss X)

end Collar
end FourEqualAreas
