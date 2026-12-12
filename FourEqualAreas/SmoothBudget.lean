import FourEqualAreas.SmoothInside

/-! Average the transported flux estimates. The same smoothing of the
four indicators preserves their sum exactly, even at boundary points. -/
noncomputable section
open MeasureTheory Set Filter
namespace FourEqualAreas
open Approx

theorem div_integrable {X : Plane → Plane} (h : TestField X) :
    Integrable (divergence X) volume := by
  apply (continuous_div h).integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact h.2.1 ?_
  intro z hz
  by_contra hn
  exact hz (by simp [divergence,fderiv_of_notMem_tsupport ℝ hn])

namespace Collar
variable (D : Collar)

theorem smooth_budget {f : Plane → ℝ} (hm : Measurable f)
    (hu : ∀ x, f x ∈ Icc (0:ℝ) 1) {c : ℝ} (h : Budget f c) :
    Budget (D.smoothValue f) (c/D.ratio) := by
  intro X
  let F := divergence X.val
  let g (z y : Plane) := D.density y * f (D.center z - y) * F z
  have hi : Integrable (Function.uncurry g) (volume.prod volume) := by
    have hh : Integrable (fun p : Plane × Plane => F p.1 * D.density p.2) (volume.prod volume) :=
      (div_integrable X.property.1).mul_prod D.kernel.integrable_normed
    have hc : Continuous D.center := (continuous_const.smul continuous_id).add continuous_const
    have hg : Measurable (fun p : Plane × Plane => f (D.center p.1 - p.2)) :=
      hm.comp ((hc.comp continuous_fst).sub continuous_snd).measurable
    apply (hh.bdd_mul hg.aestronglyMeasurable ⟨1,fun p => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hu _).1]
      exact (hu _).2⟩).congr
    exact Eventually.of_forall fun p => by unfold g Function.uncurry; ring
  have he (z : Plane) : D.smoothValue f z * F z = ∫ y, g z y := by
    rw [D.formula,← integral_mul_const]
  change (∫ z, D.smoothValue f z * F z) ≤ _
  simp_rw [he]
  rw [integral_integral_swap hi]
  have hq : Integrable (fun y => D.density y * (c/D.ratio)) volume :=
    D.kernel.integrable_normed.mul_const _
  refine (integral_mono hi.integral_prod_right hq ?_).trans_eq ?_
  · intro y
    change (∫ z, g z y) ≤ D.density y * _
    by_cases hy : D.density y = 0
    · simp [g,hy]
    let T : Inset := ⟨D.ratio,D.ratio_pos,pt D.d D.d - y,fun z hz => by
      rw [← add_sub_assoc]; exact D.inside hz hy⟩
    have hb := T.budget h X
    have hg (z : Plane) : g z y = D.density y * ((f ∘ T.act) z * divergence X.val z) := by
      simp only [g,F,Function.comp_apply,T,Inset.act,center,add_sub_assoc,mul_assoc]
    simp_rw [hg]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (D.kernel.nonneg_normed _)
  · rw [integral_mul_const,density,D.kernel.integral_normed,one_mul]

theorem smooth_unity {f : Fin 4 → Plane → ℝ} (hm : ∀ i, Measurable (f i))
    (hu : ∀ i x, f i x ∈ Icc (0:ℝ) 1) (h : ∀ᵐ x ∂volume, x ∈ square → ∑ i, f i x = 1)
    {z : Plane} (hz : z ∈ square) : ∑ i, D.smoothValue (f i) z = 1 := by
  simp_rw [D.formula]
  rw [← integral_finset_sum _ (fun i _ => D.samples_integrable (hm i) (hu i) z)]
  refine (integral_congr_ae ?_).trans (D.kernel.integral_normed (μ := volume))
  filter_upwards [(Measure.measurePreserving_sub_left volume (D.center z)).quasiMeasurePreserving.ae h]
    with y hy
  rw [← Finset.mul_sum]
  by_cases hd : D.density y = 0
  · exact (mul_eq_zero_of_left hd _).trans hd.symm
  · rw [hy (interior_subset (D.inside hz hd)),mul_one]; rfl

end Collar
end FourEqualAreas
