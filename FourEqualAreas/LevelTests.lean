import FourEqualAreas.Threshold

/-! For a fixed threshold between zero and one the indicators converge
almost everywhere. Test both area and interior perimeter on these sets. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace FourEqualAreas.Approx

variable {E : Set Plane} {P : ℕ → Set Plane}

theorem test_limit (hm : NullMeasurableSet E volume) (hs : E ⊆ square)
    (hp : ∀ n, PolySet (P n))
    (he : ∀ᵐ z ∂volume.restrict square, Tendsto (fun n => char (P n) z) atTop (𝓝 (char E z)))
    {g : Scalar} (hg : Continuous g) :
    Tendsto (fun n => ∫ z in P n, g z) atTop (𝓝 (∫ z in E, g z)) := by
  have hi (F : Set Plane) (h : F ⊆ square) (h' : NullMeasurableSet F volume) :
      (∫ z in square, char F z * g z) = ∫ z in F, g z := by
    have hz (z) (hn : z ∉ square) : char F z * g z = 0 := by
      rw [char,indicator_of_notMem (fun hx => hn (h hx)),zero_mul]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine (integral_congr_ae (f := fun z => char F z * g z)
      (g := fun z => char (toMeasurable volume F) z * g z) ?_).trans ?_
    · exact (char_ae h'.toMeasurable_ae_eq).symm.mul EventuallyEq.rfl
    · rw [char_integral (measurableSet_toMeasurable _ _),setIntegral_congr_set h'.toMeasurable_ae_eq]
  have hq (n) := hi (P n) (hp n).contained (hp n).measurable.nullMeasurableSet
  simp_rw [← hq,← hi E hs hm]
  refine tendsto_integral_of_dominated_convergence (fun z => ‖g z‖)
    (fun n => ((char_measurable (hp n).measurable).mul hg.measurable).aestronglyMeasurable)
    (inside_integrable hg.norm (Subset.refl square)) ?_ ?_
  · intro n
    filter_upwards with z
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (char_range _ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (char_range _ _).2
  · filter_upwards [he] with z hz
    exact hz.mul_const _

theorem indicator_limit {v : ℕ → Scalar}
    (h : ∀ᵐ z ∂volume.restrict square, Tendsto (fun n => v n z) atTop (𝓝 (char E z)))
    {t : ℝ} (ht : t ∈ levels) :
    ∀ᵐ z ∂volume.restrict square,
      Tendsto (fun n => char (level (v n) t) z) atTop (𝓝 (char E z)) := by
  filter_upwards [h,ae_restrict_mem square_measurable] with z hz hs
  apply tendsto_const_nhds.congr'
  by_cases he : z ∈ E
  · have hu : t < char E z := by simpa [char,he] using ht.2
    filter_upwards [hz.eventually_const_lt hu] with n hn
    have hn' : z ∈ level (v n) t := ⟨hs,hn⟩
    simp [char,he,hn']
  · have hu : char E z < t := by simpa [char,he] using ht.1
    filter_upwards [hz.eventually_lt_const hu] with n hn
    have hn' : z ∉ level (v n) t := fun g => hn.not_ge g.2.le
    simp [char,he,hn']

theorem sum_lower {A : Cells} (h : Admissible A) {Q : ℕ → Cells}
    (hp : ∀ n i, PolySet (Q n i))
    (he : ∀ i, ∀ᵐ z ∂volume.restrict square,
      Tendsto (fun n => char (Q n i) z) atTop (𝓝 (char (A i) z))) :
    relativeSum A ≤ liminf (fun n => relativeSum (Q n)) atTop := by
  by_contra! hn
  obtain ⟨X,hX⟩ := four_tests hn
  have hu := tendsto_finset_sum Finset.univ fun i _ => ENNReal.tendsto_ofReal
    (test_limit (h.measurable i) (h.contained i) (fun n => hp n i) (he i)
      (continuous_div (X i).property.1))
  apply hX.not_ge
  rw [← hu.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n =>
    Finset.sum_le_sum fun i _ => value_le (Q n i) (X i))

end FourEqualAreas.Approx
