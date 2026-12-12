import FourEqualAreas.OrderCost

/-! Pass the two-order estimate to hard labels, without any assumption
of transversal boundaries or disjoint input sets. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace FourEqualAreas.Approx

variable {E : Cells} {u : ℕ → Four Scalar}

theorem four_tests {b : ℝ≥0∞} (h : b < relativeSum E) :
    ∃ X : Four InteriorTest, b < ∑ i, ENNReal.ofReal (∫ z in E i, divergence (X i).val z) := by
  letI : Nonempty InteriorTest := ⟨zeroTest⟩
  rw [relativeSum,Fin.sum_univ_four] at h
  simp only [relative,ENNReal.iSup_add,ENNReal.add_iSup,lt_iSup_iff] at h
  obtain ⟨x₃,x₂,x₁,x₀,h⟩ := h
  refine ⟨![x₀,x₁,x₂,x₃],?_⟩
  rw [Fin.sum_univ_four]
  exact h

theorem resolves.above (h : resolves u E) (hm : ∀ i, NullMeasurableSet (E i) volume)
    {b : ℕ → ℝ} {c : ℝ} (hb : Tendsto b atTop (𝓝 c)) (hc : ENNReal.ofReal c < relativeSum E) :
    ∀ᶠ n in atTop, b n < cost (u n) := by
  obtain ⟨X,hX⟩ := four_tests hc
  have he := tendsto_finset_sum Finset.univ fun i _ =>
    ENNReal.tendsto_ofReal ((h i).flux (hm i) (X i))
  filter_upwards [(ENNReal.tendsto_ofReal hb).eventually_lt he hX] with n hn
  apply lt_of_not_ge
  intro hle
  apply hn.not_ge
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hle)
  rw [cost,ENNReal.ofReal_sum_of_nonneg (fun i _ => energy_nonneg _)]
  exact Finset.sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal (energy_budget ((h i).1 n) (X i))

theorem prefer_measurable (h : ∀ i, NullMeasurableSet (E i) volume) (i) :
    NullMeasurableSet (prefer exclude E i) volume := by
  fin_cases i
  · exact h 0
  · exact (h 1).diff (h 0)
  · exact ((h 2).diff (h 1)).diff (h 0)
  · exact (((h 3).diff (h 2)).diff (h 1)).diff (h 0)

theorem resolves.cheaper (h : resolves u E) (hm : ∀ i, NullMeasurableSet (E i) volume)
    {b : ℕ → ℝ} {c : ℝ} (hb : Tendsto b atTop (𝓝 c)) (hc : ∀ n, cost (u n) ≤ b n) :
    relativeSum (prefer exclude E) ≤ ENNReal.ofReal c ∨
    relativeSum (prefer exclude (backward E)) ≤ ENNReal.ofReal c := by
  by_contra! hn
  have hr : ∀ i, NullMeasurableSet (backward E i) volume := fun i => hm i.rev
  obtain ⟨n,h₁,h₂⟩ := ((h.preferred.above (prefer_measurable hm) hb hn.1).and
    (h.reversed.preferred.above (prefer_measurable hr) hb hn.2)).exists
  have hs : ∀ i, Soft (u n i) := fun i => ⟨(h i).1 n,(h i).2.1 n⟩
  have he := (order_cost hs).trans (mul_le_mul_of_nonneg_left (hc n) (by norm_num))
  exact (add_lt_add h₁ h₂).not_ge (by rw [← two_mul]; exact he)

theorem order_bound (hm : ∀ i, MeasurableSet (E i)) (hs : ∀ i, E i ⊆ square) :
    relativeSum (prefer exclude E) ≤ relativeSum E ∨
    relativeSum (prefer exclude (backward E)) ≤ relativeSum E := by
  by_cases hf : relativeSum E = ∞
  · exact Or.inl (hf ▸ le_top)
  have ht (i) := ENNReal.sum_ne_top.mp hf i (Finset.mem_univ _)
  let u (n : ℕ) (i : Fin 4) := (Collar.seq n).smoothValue (char (E i))
  have hi (i) := (char_integrable (hm i) (Repair.finite_area (hs i))).locallyIntegrable
  have hu (n i) : ContDiff ℝ 2 (u n i) :=
    ((Collar.seq n).regular (hi i)).of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  have h : resolves u E := fun i => ⟨fun n => (hu n i).of_le (by norm_num),
    fun n => (Collar.seq n).range_value (char_measurable (hm i)) (char_range _),Collar.converge (hi i)⟩
  have hb : Tendsto (fun n => (relativeSum E).toReal / (Collar.seq n).ratio)
      atTop (𝓝 (relativeSum E).toReal) := by
    simpa using (tendsto_const_nhds (x := (relativeSum E).toReal)).div Collar.ratio_one one_ne_zero
  have hc (n) : cost (u n) ≤ (relativeSum E).toReal / (Collar.seq n).ratio := by
    rw [relativeSum,ENNReal.toReal_sum (fun i _ => ht i),Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => ((Collar.seq n).smooth_budget (char_measurable (hm i))
      (char_range _) (char_budget (hm i) (ht i))).energy_le (hu n i)
  simpa only [ENNReal.ofReal_toReal hf] using
    h.cheaper (fun i => (hm i).nullMeasurableSet) hb hc

end FourEqualAreas.Approx
