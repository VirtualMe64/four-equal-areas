import FourEqualAreas.SmoothLimit

/-! Simultaneous smooth approximation with nonnegative weights summing
to one on the entire square and asymptotically sharp variation estimates. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace FourEqualAreas.Approx

theorem char_range (E : Set Plane) (x : Plane) : char E x ∈ Icc (0:ℝ) 1 := by
  by_cases h : x ∈ E <;> simp [char,h]

theorem char_measurable {E : Set Plane} (hm : MeasurableSet E) :
    Measurable (char E) := measurable_const.indicator hm

theorem char_integrable {E : Set Plane} (hm : MeasurableSet E) (hf : volume E ≠ ∞) :
    Integrable (char E) volume :=
  (integrableOn_const hf).integrable_indicator hm

theorem char_ae {E F : Set Plane} (h : E =ᵐ[volume] F) : char E =ᵐ[volume] char F := by
  filter_upwards [h] with x hx
  have he : x ∈ E ↔ x ∈ F := propext_iff.mp hx
  by_cases hh : x ∈ E
  · simp [char,hh,he.mp hh]
  · simp [char,hh,mt he.mpr hh]

theorem char_sum {A : Cells} (ha : Repair.Tiling A) :
    ∀ᵐ x ∂volume, x ∈ square → ∑ i, char (A i) x = 1 := by
  filter_upwards [ha.unique_ae] with x hx hs
  obtain ⟨i,hi,h⟩ := hx hs
  rw [Finset.sum_eq_single i]
  · simp [char,hi]
  · exact fun j _ hn => indicator_of_notMem (fun g => hn (h j g)) _
  · simp

variable {A : Cells}

structure SmoothSequence (A : Cells) where
  f : ℕ → Fin 4 → Plane → ℝ
  smooth : ∀ n i, ContDiff ℝ 2 (f n i)
  unit : ∀ n i x, f n i x ∈ Icc (0:ℝ) 1
  sum : ∀ n x, x ∈ square → ∑ i, f n i x = 1
  limit : ∀ i, ∀ᵐ x ∂volume.restrict square, Tendsto (fun n => f n i x) atTop (𝓝 (char (A i) x))
  bound : ∀ n i, Budget (f n i) ((relative (A i)).toReal / (Collar.seq n).ratio)

theorem smooth_sequence (ha : Admissible A) (hf : relativeSum A ≠ ∞) :
    Nonempty (SmoothSequence A) := by
  let E i := toMeasurable volume (A i)
  have hm (i) : MeasurableSet (E i) := measurableSet_toMeasurable _ _
  have he (i) : E i =ᵐ[volume] A i := (ha.measurable i).toMeasurable_ae_eq
  have hi (i) := (char_integrable (hm i) (by
    rw [measure_congr (he i)]
    exact Repair.finite_area (ha.contained i))).locallyIntegrable
  have hu : ∀ᵐ x ∂volume, x ∈ square → ∑ i, char (E i) x = 1 := by
    filter_upwards [char_sum ha.tiling,ae_all_iff.mpr (fun i => char_ae (he i))] with x hx hh hs
    simp_rw [hh]
    exact hx hs
  refine ⟨⟨fun n i => (Collar.seq n).smoothValue (char (E i)),fun n i =>
    ((Collar.seq n).regular (hi i)).of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)),fun n i =>
    (Collar.seq n).range_value (char_measurable (hm i)) (char_range _),
    fun n x hx => (Collar.seq n).smooth_unity (fun i => char_measurable (hm i))
      (fun i => char_range _) hu hx,?_,?_⟩⟩
  · intro i
    filter_upwards [Collar.converge (hi i),ae_restrict_of_ae (char_ae (he i))] with x hx he'
    rwa [he'] at hx
  · intro n i
    have ht : relative (E i) ≠ ∞ := by
      rw [relative_congr (he i)]
      exact ENNReal.sum_ne_top.mp hf i (Finset.mem_univ _)
    rw [← relative_congr (he i)]
    exact (Collar.seq n).smooth_budget (char_measurable (hm i)) (char_range _) (char_budget (hm i) ht)

theorem SmoothSequence.approx (S : SmoothSequence A) (ha : Admissible A) (i : Fin 4) :
    Tendsto (fun n => ∫ z in square, |S.f n i z - char (A i) z|) atTop (𝓝 0) := by
  have hm : AEStronglyMeasurable (char (A i)) (volume.restrict square) :=
    (char_measurable (measurableSet_toMeasurable volume (A i))).aestronglyMeasurable.congr
      (ae_restrict_of_ae (char_ae (ha.measurable i).toMeasurable_ae_eq))
  have he : (0:ℝ) = ∫ _ : Plane in square, (0:ℝ) := by simp
  conv_rhs => rw [he]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => ((S.smooth n i).continuous.aestronglyMeasurable.sub hm).norm)
    (integrableOn_const square_compact.measure_lt_top.ne) ?_ ?_
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_abs,abs_le]
    have h := S.unit n i x
    have h' := char_range (A i) x
    constructor <;> linarith only [h.1,h.2,h'.1,h'.2]
  · filter_upwards [S.limit i] with x hx
    simpa only [sub_self,abs_zero] using (hx.sub_const (char (A i) x)).abs

end FourEqualAreas.Approx
