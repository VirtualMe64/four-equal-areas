import FourEqualAreas.GradientTest

/-! The dual interior bound controls the classical integral of the
gradient norm for each smooth approximant. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace FourEqualAreas.Approx

variable {f : Plane → ℝ} {c : ℝ}

theorem slope_continuous (h : ContDiff ℝ 1 f) : Continuous (slope f) :=
  (h.continuous_fderiv le_rfl).norm

theorem energy_nonneg (f : Plane → ℝ) : 0 ≤ energy f :=
  integral_nonneg fun _ => norm_nonneg _

theorem Budget.energy_le (hb : Budget f c) (h : ContDiff ℝ 2 f) : energy f ≤ c := by
  have h' : ContDiff ℝ 1 f := h.of_le (by norm_num)
  have hs := slope_continuous h'
  obtain ⟨M,hm⟩ := square_compact.exists_bound_of_continuousOn hs.continuousOn
  have hp : 0 ≤ M := (norm_nonneg _).trans (hm _ (corner_inside 0))
  apply le_of_forall_pos_le_add
  intro ε he
  have hn : 0 < 8*M+1 := by positivity
  let D : Collar := ⟨min (1/8) (ε/(8*M+1)),lt_min (by norm_num) (div_pos he hn),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  have hd := (le_div_iff₀ hn).mp (show D.d ≤ ε/(8*M+1) from min_le_right _ _)
  obtain ⟨X,hX⟩ := slope_test h D
  have hi := inside_integrable (D.weight_smooth.continuous.mul hs) (Subset.refl square)
  have hj : IntegrableOn (fun z => -fderiv ℝ f z (X.val z)) square volume := (inside_integrable ((h'.continuous_fderiv le_rfl).clm_apply X.property.1.1.continuous)
    (Subset.refl square)).neg
  have hk : IntegrableOn (fun _ => D.d) square volume := integrableOn_const square_compact.measure_lt_top.ne
  have hle : (∫ z in square, D.weight z * slope f z) ≤
      (∫ z in square, -fderiv ℝ f z (X.val z) + D.d) :=
    integral_mono hi (hj.add hk) hX
  rw [integral_add hj hk,← parts h' X,setIntegral_const,Measure.real_def,square_volume,
    ENNReal.toReal_one,one_smul] at hle
  change (∫ z in square, slope f z) ≤ _
  refine (D.discarded (Subset.refl square) hs hp hm).trans ?_
  linarith only [hle,hb X,hd]

theorem budget_iff_energy_le (h : ContDiff ℝ 2 f) : Budget f c ↔ energy f ≤ c := by
  exact ⟨fun hb => hb.energy_le h,
    fun he X => (energy_budget (h.of_le (by norm_num)) X).trans he⟩

theorem SmoothSequence.energy_le {A : Cells} (S : SmoothSequence A) (n : ℕ) (i : Fin 4) :
    energy (S.f n i) ≤ (relative (A i)).toReal / (Collar.seq n).ratio :=
  (S.bound n i).energy_le (S.smooth n i)

end FourEqualAreas.Approx
