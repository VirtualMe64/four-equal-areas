import FourEqualAreas.SupportSlice

/-! Summed projection lengths pay for two intervals, including any overlap,
if the points of overlap are covered by two distinct edges. -/
noncomputable section
open MeasureTheory Set Real Finset
namespace FourEqualAreas

theorem two_intervals {ι : Type} (I : Finset ι) (a b : ι → ℝ) {p q r : ℝ}
    {E : Set ℝ} (he : E.Finite)
    (hc : ∀ t ≤ r, t ∉ E → (p < t ∨ q < t) →
      (∃ e ∈ I, t ∈ uIcc (a e) (b e)) ∧
      (p < t → q < t → Covered I 2 (fun i => t ∈ uIcc (a i) (b i)))) :
    (r-p)+(r-q) ≤ ∑ i ∈ I, |b i - a i| := by
  let f (i : ι) := (uIcc (a i) (b i)).indicator (1 : ℝ → ℝ)
  have hi (i : ι) (_ : i ∈ I) : Integrable (f i) volume :=
    (integrable_indicator_iff measurableSet_uIcc).mpr
      (integrableOn_const (by rw [Set.uIcc,Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  let g (x : ℝ) := (Ioc x r).indicator (1 : ℝ → ℝ)
  have hg (x : ℝ) : Integrable (g x) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  have hn (i : ι) (t : ℝ) : 0 ≤ f i t := indicator_nonneg (fun _ _ => zero_le_one) _
  have had : ∀ᵐ t ∂volume, t ∉ E := by
    rw [ae_iff]
    simpa using he.measure_zero volume
  have hu : (fun t => g p t + g q t) ≤ᵐ[volume] (fun t => ∑ i ∈ I, f i t) := by
    filter_upwards [had] with t ht
    have once (hr : t ≤ r) (h : p < t ∨ q < t) : 1 ≤ ∑ i ∈ I, f i t := by
      obtain ⟨i,hi,he⟩ := (hc t hr ht h).1
      exact (show (1:ℝ) = f i t from (indicator_of_mem he (1 : ℝ → ℝ)).symm).le.trans
        (single_le_sum (f := fun i => f i t) (fun i _ => hn i t) hi)
    unfold g
    by_cases hp : t ∈ Ioc p r <;> by_cases hq : t ∈ Ioc q r
    · rw [indicator_of_mem hp,indicator_of_mem hq,Pi.one_apply,one_add_one_eq_two]
      obtain ⟨J,hj,hm,hj'⟩ := (hc t hp.2 ht (Or.inl hp.1)).2 hp.1 hq.1
      refine hm.trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg hj (fun i _ _ => hn i t)))
      have hj₁ (i : ι) (hi : i ∈ J) : f i t = 1 := indicator_of_mem (hj' i hi) _
      rw [sum_congr rfl hj₁]
      simp
    · rw [indicator_of_mem hp,indicator_of_notMem hq,add_zero]
      exact once hp.2 (Or.inl hp.1)
    · rw [indicator_of_notMem hp,indicator_of_mem hq,zero_add]
      exact once hq.2 (Or.inr hq.1)
    · rw [indicator_of_notMem hp,indicator_of_notMem hq,zero_add]
      exact sum_nonneg fun i _ => hn i t
  have h := integral_mono_ae ((hg p).add (hg q)) (integrable_finset_sum I hi) hu
  simp only [Pi.add_apply] at h
  rw [integral_add (hg p) (hg q),integral_finset_sum I hi] at h
  have hv (x : ℝ) : r-x ≤ ∫ t, g x t := by
    unfold g
    rw [integral_indicator_one measurableSet_Ioc,volume_real_Ioc]
    exact le_max_left _ _
  refine (add_le_add (hv p) (hv q)).trans (h.trans ?_)
  apply sum_le_sum
  intro i _
  unfold f
  rw [integral_indicator_one measurableSet_uIcc,Set.uIcc,volume_real_Icc,max_sub_min_eq_abs,
    max_eq_left (abs_nonneg _),abs_sub_comm]

end FourEqualAreas
