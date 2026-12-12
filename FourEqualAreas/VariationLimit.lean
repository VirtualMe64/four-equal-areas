import FourEqualAreas.Energy

/-! Lower semicontinuity at characteristic functions follows by testing
one fixed field at a time. Together with the inset estimate this gives
convergence of the four individual variation integrals. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace FourEqualAreas.Approx

def Recovers (u : ℕ → Plane → ℝ) (E : Set Plane) : Prop :=
  (∀ n, ContDiff ℝ 1 (u n)) ∧ (∀ n z, u n z ∈ Icc (0:ℝ) 1) ∧
  ∀ᵐ z ∂volume.restrict square, Tendsto (fun n => u n z) atTop (𝓝 (char E z))

variable {u : ℕ → Plane → ℝ} {E : Set Plane}

theorem Recovers.flux (h : Recovers u E) (hm : NullMeasurableSet E volume) (X : InteriorTest) :
    Tendsto (fun n => ∫ z, u n z * divergence X.val z) atTop
      (𝓝 (∫ z in E, divergence X.val z)) := by
  have hz (f : Plane → ℝ) :
      (∫ z, f z * divergence X.val z) = ∫ z in square, f z * divergence X.val z := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hn
    have he : z ∉ tsupport X.val := fun ht => hn (interior_subset (X.property.2 ht))
    simp [divergence,fderiv_of_notMem_tsupport ℝ he]
  rw [← setIntegral_congr_set hm.toMeasurable_ae_eq,
    ← char_integral (measurableSet_toMeasurable _ _)]
  simp_rw [hz]
  have hc := continuous_div X.property.1
  refine tendsto_integral_of_dominated_convergence (fun z => ‖divergence X.val z‖)
    (fun n => ((h.1 n).continuous.mul hc).aestronglyMeasurable)
    (inside_integrable hc.norm (Subset.refl square)) ?_ ?_
  · intro n
    filter_upwards with z
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (h.2.1 n z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (h.2.1 n z).2
  · filter_upwards [h.2.2,ae_restrict_of_ae (char_ae hm.toMeasurable_ae_eq)] with z hu he
    rw [he]
    exact hu.mul_const _

theorem Recovers.eventually_above (h : Recovers u E) (hm : NullMeasurableSet E volume)
    {a : ℝ} (ha : ENNReal.ofReal a < relative E) :
    ∀ᶠ n in atTop, a < energy (u n) := by
  obtain ⟨X,hx⟩ := lt_iSup_iff.mp ha
  have hp := ENNReal.ofReal_pos.mp ((bot_le : 0 ≤ ENNReal.ofReal a).trans_lt hx)
  have he := (ENNReal.ofReal_lt_ofReal_iff hp).mp hx
  filter_upwards [(h.flux hm X).eventually_const_lt he] with n hn
  exact hn.trans_le (energy_budget (h.1 n) X)

theorem Recovers.lower (h : Recovers u E) (hm : NullMeasurableSet E volume)
    {a : ℝ} (ha : a < (relative E).toReal) :
    ∀ᶠ n in atTop, a < energy (u n) := by
  rcases lt_or_ge a 0 with hn|hn
  · exact Eventually.of_forall fun n => hn.trans_le (energy_nonneg _)
  have hf : relative E ≠ ∞ := by
    intro ht
    rw [ht,ENNReal.toReal_top] at ha
    exact ha.not_ge hn
  exact h.eventually_above hm ((ENNReal.ofReal_lt_iff_lt_toReal hn hf).mpr ha)

variable {A : Cells} (S : SmoothSequence A)
theorem SmoothSequence.recovers (i : Fin 4) :
    Recovers (fun n => S.f n i) (A i) :=
  ⟨fun n => (S.smooth n i).of_le (by norm_num),fun n => S.unit n i,S.limit i⟩

theorem SmoothSequence.strict (ha : Admissible A) (i : Fin 4) :
    Tendsto (fun n => energy (S.f n i)) atTop (𝓝 (relative (A i)).toReal) := by
  refine tendsto_order.mpr ⟨fun _ he => (S.recovers i).lower (ha.measurable i) he,?_⟩
  intro a ha'
  have h : Tendsto (fun n => (relative (A i)).toReal / (Collar.seq n).ratio)
      atTop (𝓝 (relative (A i)).toReal) := by
    simpa using (tendsto_const_nhds (x := (relative (A i)).toReal)).div
      Collar.ratio_one one_ne_zero
  filter_upwards [h.eventually_lt_const ha'] with n hn
  exact (S.energy_le n i).trans_lt hn

end FourEqualAreas.Approx
