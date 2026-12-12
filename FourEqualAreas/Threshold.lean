import FourEqualAreas.LayerLimit

/-! The limiting average cannot be smaller than the original perimeter.
Equality in Fatou's inequality supplies a common low threshold for
which the whole sum is sharp along arbitrarily fine approximations. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace FourEqualAreas.Approx

theorem threshold {g : ℕ → ℝ → ℝ≥0∞} {b : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hm : ∀ n, Measurable (g n)) (hb : ∀ n, (∫⁻ t in levels, g n t) ≤ b n)
    (ht : Tendsto b atTop (𝓝 c)) (hf : c ≠ ∞)
    (hl : ∀ t ∈ levels, c ≤ liminf (fun n => g n t) atTop) :
    ∃ t ∈ Ioo (1/16 : ℝ) (1/8), liminf (fun n => g n t) atTop = c := by
  let l (t : ℝ) := liminf (fun n => g n t) atTop
  have hu : (∫⁻ t in levels, l t) ≤ c :=
    (lintegral_liminf_le hm).trans ((liminf_le_liminf (Eventually.of_forall hb)).trans_eq ht.liminf_eq)
  have hc : (∫⁻ _ in levels, c) = c := by
    rw [setLIntegral_const,levels,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,mul_one]
  have he : (fun _ => c) =ᵐ[volume.restrict levels] l := by
    apply ae_eq_of_ae_le_of_lintegral_le _ (show (∫⁻ _ in levels, c) ≠ ∞ by rwa [hc]) (Measurable.liminf hm).aemeasurable
    · exact hu.trans_eq hc.symm
    · filter_upwards [ae_restrict_mem (show MeasurableSet levels from measurableSet_Ioo)] with t h
      exact hl t h
  let J := Ioo (1/16 : ℝ) (1/8)
  have hj : J ⊆ levels := Ioo_subset_Ioo (by norm_num) (by norm_num)
  have hn : volume J ≠ 0 := by
    unfold J
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  by_contra! h
  have h' : ∀ᵐ t ∂volume.restrict J, False := by
    filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Ioo),
      ae_restrict_of_ae_restrict_of_subset hj he] with t ht he'
    exact h t ht he'.symm
  rw [ae_iff] at h'
  exact hn (by simpa using h')

theorem near_liminf {g : ℕ → ℝ≥0∞} {p : ℕ → Prop} {c : ℝ≥0∞}
    (hp : ∀ᶠ n in atTop, p n) (h : liminf g atTop < c) :
    ∃ n, p n ∧ g n ≤ c := by
  by_contra! hn
  apply h.not_ge
  refine le_liminf_of_le (h := ?_)
  filter_upwards [hp] with n hpn
  exact (hn n hpn).le

end FourEqualAreas.Approx
