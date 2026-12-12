import FourEqualAreas.TileCutoff

/-! The perimeter increase from deleting a square of side s is at most
a universal multiple of s. The width of the cutoff strip may depend on
the test field, while the perimeter bound is uniform over all fields. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
namespace FourEqualAreas.Repair

theorem Control.complement {f : Plane → ℝ} {k : ℝ} (h : Control f k) :
    Control (fun z => 1 - f z) k := by
  refine ⟨contDiff_const.sub h.smooth,fun z =>
    ⟨sub_nonneg.mpr (h.unit z).2,sub_le_self _ (h.unit z).1⟩,fun z => ?_⟩
  rw [fderiv_const_sub,norm_neg]
  exact h.bound z

theorem Control.field {f : Plane → ℝ} {k : ℝ} (h : Control f k)
    {X : Plane → Plane} (hx : TestField X) : TestField (fun z => f z • X z) := by
  refine ⟨h.smooth.smul hx.1,(hx.2.1.smul_left (f := f)),fun z => ?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (h.unit z).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h.unit z).2).trans (hx.2.2 z)

theorem Control.div_bound {f : Plane → ℝ} {k : ℝ} (h : Control f k)
    {X : Plane → Plane} (hx : TestField X) {z : Plane} {D : ℝ} (hd : ‖fderiv ℝ X z‖ ≤ D) :
    ‖divergence (fun w => f w • X w) z‖ ≤ 2*(D+k) := by
  refine (Mask.divergence_bound _ _).trans ?_
  rw [fderiv_fun_smul (h.smooth.differentiable le_rfl z) (hx.1.differentiable le_rfl z)]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (by norm_num)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (h.unit z).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h.unit z).2).trans hd
  · rw [ContinuousLinearMap.norm_smulRight_apply]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hx.2.2 z)).trans (h.bound z)

namespace Tile
variable (B : Tile)

theorem flux_error {C : ℝ} (hc : 0 ≤ C) (hb : ∀ t, ‖fderiv ℝ smoothTransition t‖ ≤ C)
    {E : Set Plane} (he : E ⊆ square) {X : Plane → Plane} (hx : TestField X) :
    ∃ Y, TestField Y ∧ (∫ z in E \ B.region, divergence X z) ≤
      (∫ z in E, divergence Y z) + (16*(1+4*C))*B.s := by
  obtain ⟨D,hD⟩ := square_compact.exists_bound_of_continuousOn
    (hx.1.continuous_fderiv le_rfl).continuousOn
  have hd : 0 ≤ D := (norm_nonneg _).trans (hD (pt 0 0)
    ((square_iff _).mpr ⟨⟨le_rfl,zero_le_one⟩,le_rfl,zero_le_one⟩))
  let δ := min (B.s/4) (1/(D+1))
  have hδ : 0 < δ := lt_min (div_pos B.pos (by norm_num)) (by positivity)
  have hs : 4*δ ≤ B.s := by linarith [show δ ≤ B.s/4 from min_le_left _ _]
  have hd' : D ≤ 1/δ := by
    have hu := (le_div_iff₀ (by positivity : 0 < D+1)).mp (show δ ≤ 1/(D+1) from min_le_right _ _)
    rw [le_div_iff₀ hδ]
    nlinarith
  let Y (z : Plane) := (1 - B.mask δ z) • X z
  have hmask := (B.mask_control hδ hc hb).complement
  have hy : TestField Y := hmask.field hx
  refine ⟨Y,hy,?_⟩
  let f := B.regionᶜ.indicator (divergence X)
  have hm : MeasurableSet B.region := (rect_closed _ _ _ _).measurableSet
  have hf : Integrable f (volume.restrict E) :=
    (inside_integrable (continuous_div hx) he).indicator hm.compl
  have eq : (∫ z in E \ B.region, divergence X z) = ∫ z in E, f z := by
    unfold f
    rw [integral_indicator hm.compl,Measure.restrict_restrict hm.compl,diff_eq_compl_inter]
  have hzero (z : Plane) (hz : z ∉ B.region \ B.core δ) : f z - divergence Y z = 0 := by
    by_cases h : z ∈ B.region
    · have hz' : z ∈ B.core δ := by_contra fun g => hz ⟨h,g⟩
      have hg : Y =ᶠ[𝓝 z] 0 := by
        filter_upwards [B.mask_in hδ hz'] with x hx'
        simp [Y,hx']
      simp [f,h,divergence,hg.fderiv_eq]
    · have hg : Y =ᶠ[𝓝 z] X := by
        filter_upwards [B.mask_out hδ h] with x hx'
        simp [Y,hx']
      simp [f,h,divergence,hg.fderiv_eq]
  rw [eq,← sub_le_iff_le_add',← integral_sub hf (inside_integrable (continuous_div hy) he)]
  have hmc : MeasurableSet (B.core δ) := (rect_closed _ _ _ _).measurableSet
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict E) hzero,
    Measure.restrict_restrict (hm.diff hmc)]
  have ht : volume (B.region \ B.core δ) ≠ ∞ :=
    measure_ne_top_of_subset (diff_subset.trans B.inside) square_compact.measure_lt_top.ne
  have hf' : volume ((B.region \ B.core δ) ∩ E) < ∞ :=
    lt_of_le_of_ne le_top (measure_ne_top_of_subset inter_subset_left ht)
  let K := 2*(1/δ+4*C/δ)
  have hk : 0 ≤ K := by unfold K; positivity
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := K) hf' ?_).trans ?_
  · intro z hz
    have h : z ∉ B.regionᶜ := notMem_compl_iff.mpr hz.1.1
    unfold f
    rw [indicator_of_notMem h,zero_sub,norm_neg]
    exact hmask.div_bound hx ((hD _ (he hz.2)).trans hd')
  · refine (mul_le_mul_of_nonneg_left ((measureReal_mono inter_subset_left ht).trans
      (B.strip_area hδ hs)) hk).trans ?_
    unfold K
    exact le_of_eq (by field_simp; ring)

theorem removal :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B : Tile, ∀ E ⊆ square,
      perimeter (E \ B.region) ≤ perimeter E + ENNReal.ofReal (K*B.s) := by
  obtain ⟨C,hc,hb⟩ := transition_bound
  refine ⟨16*(1+4*C),by positivity,fun B E he => iSup_le fun X => ?_⟩
  obtain ⟨Y,hy,h⟩ := B.flux_error hc hb he X.property
  exact (ENNReal.ofReal_le_ofReal h).trans
    (ENNReal.ofReal_add_le.trans (add_le_add (le_iSup
      (fun Z : {Z : Plane → Plane // TestField Z} => ENNReal.ofReal
        (∫ z in E, divergence Z.val z)) ⟨Y,hy⟩) le_rfl))

end Tile
end FourEqualAreas.Repair
