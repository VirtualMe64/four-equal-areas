import FourEqualAreas.SquareCut
import FourEqualAreas.NoCorners

/-! Integrate a finite covering with multiplicity. Exceptional levels
may be discarded, including levels through any of the mesh vertices. -/
noncomputable section
open MeasureTheory Set Real Finset
namespace FourEqualAreas

def Covered {ι : Type} (I : Finset ι) (m : ℝ) (p : ι → Prop) :=
  ∃ J ⊆ I, m ≤ (J.card : ℝ) ∧ ∀ e ∈ J, p e

theorem Covered.mono {ι : Type} {I : Finset ι} {m : ℝ} {p q : ι → Prop}
    (h : Covered I m p) (f : ∀ e ∈ I, p e → q e) : Covered I m q := by
  obtain ⟨J,hj,hm,h⟩ := h
  exact ⟨J,hj,hm,fun e he => f e (hj he) (h e he)⟩

theorem multiplicity {ι : Type} (I : Finset ι) (a b : ι → ℝ) {m l r : ℝ} (hm : 0 ≤ m)
    {E : Set ℝ} (he : E.Finite)
    (hc : ∀ t ∈ Icc l r, t ∉ E → Covered I m (fun i => t ∈ uIcc (a i) (b i))) :
    m * (r-l) ≤ ∑ i ∈ I, |b i - a i| := by
  let f (i : ι) := (uIcc (a i) (b i)).indicator (1 : ℝ → ℝ)
  have hi (i : ι) (_ : i ∈ I) : Integrable (f i) volume :=
    (integrable_indicator_iff measurableSet_uIcc).mpr (integrableOn_const (by rw [Set.uIcc,Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hg : Integrable ((Icc l r).indicator (1 : ℝ → ℝ)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hn (i : ι) (t : ℝ) : 0 ≤ f i t :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have had : ∀ᵐ t ∂volume, t ∉ E := by
    rw [ae_iff]
    simpa using he.measure_zero volume
  have hu : (fun t => m * (Icc l r).indicator (1 : ℝ → ℝ) t) ≤ᵐ[volume]
      (fun t => ∑ i ∈ I, f i t) := by
    filter_upwards [had] with t ht
    by_cases h : t ∈ Icc l r
    · obtain ⟨J,hj,hm',hj'⟩ := hc t h ht
      rw [indicator_of_mem h,Pi.one_apply,mul_one]
      refine hm'.trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg hj (fun i _ _ => hn i t)))
      have hj₁ (i : ι) (hi : i ∈ J) : f i t = 1 := indicator_of_mem (hj' i hi) _
      rw [sum_congr rfl hj₁]
      simp
    · rw [indicator_of_notMem h,mul_zero]
      exact sum_nonneg fun i _ => hn i t
  have h := integral_mono_ae (hg.const_mul m) (integrable_finset_sum I hi) hu
  rw [integral_const_mul,integral_indicator_one measurableSet_Icc,volume_real_Icc,
    integral_finset_sum I hi] at h
  refine (mul_le_mul_of_nonneg_left (le_max_left _ 0) hm).trans (h.trans ?_)
  apply sum_le_sum
  intro i _
  unfold f
  rw [integral_indicator_one measurableSet_uIcc,Set.uIcc,volume_real_Icc,max_sub_min_eq_abs,
    max_eq_left (abs_nonneg _),abs_sub_comm]

end FourEqualAreas
