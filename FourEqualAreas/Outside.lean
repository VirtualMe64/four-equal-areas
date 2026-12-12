import FourEqualAreas.Relative
import FourEqualAreas.OuterFlux

/-! Every admissible partition pays at least four units for the outer boundary,
in addition to the sum of its relative perimeters. No trace theorem is assumed. -/

noncomputable section
open MeasureTheory Real Set
open scoped ENNReal

namespace FourEqualAreas

abbrev InteriorTest := {X : Plane → Plane // TestField X ∧ tsupport X ⊆ interior square}

def zeroTest : InteriorTest :=
  ⟨0, ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, by simp [tsupport]⟩

theorem continuous_div {X : Plane → Plane} (hx : TestField X) :
    Continuous (divergence X) := by
  have h := (FluxField.ofTest X hx).cx.add (FluxField.ofTest X hx).cy
  unfold divergence
  simpa only [FluxField.ofTest, Fin.sum_univ_two] using h

theorem div_sum {X Y : Plane → Plane} (hx : TestField X) (hy : TestField Y) :
    divergence (X+Y) = fun z => divergence X z + divergence Y z := by
  funext z
  simp only [divergence, fderiv_add (hx.1.differentiable le_rfl z)
    (hy.1.differentiable le_rfl z), ContinuousLinearMap.add_apply, PiLp.add_apply,
    Finset.sum_add_distrib]

theorem div_partition {A : Cells} (ha : Admissible A) {Y : Plane → Plane} (hy : TestField Y) :
    (∑ i, ∫ z in A i, divergence Y z) = ∫ z in square, divergence Y z := by
  have hu : (⋃ i, A i) ⊆ square := iUnion_subset ha.contained
  have he : square =ᵐ[volume] ⋃ i, A i :=
    ae_eq_set.mpr ⟨ha.cover, by rw [diff_eq_empty.mpr hu, measure_empty]⟩
  have h := integral_iUnion_ae ha.measurable (fun i j hn => ha.overlap i j hn)
    (inside_integrable (continuous_div hy) hu)
  rw [tsum_fintype] at h
  rw [setIntegral_congr_set he, h]

theorem test_field_sum {X Y : Plane → Plane} (hx : TestField X) (hy : TestField Y)
    (h : ∀ z ∈ tsupport X, Y z = 0) : TestField (X+Y) := by
  refine ⟨hx.1.add hy.1, hx.2.1.add hy.2.1, ?_⟩
  intro z
  by_cases hz : X z = 0
  · simpa only [Pi.add_apply, hz, zero_add] using hy.2.2 z
  · rw [Pi.add_apply, h z (subset_tsupport X hz), add_zero]
    exact hx.2.2 z

theorem combined_flux {A : Cells} (ha : Admissible A) (X : Fin 4 → InteriorTest)
    {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal ((∑ i, ∫ z in A i, divergence (X i).val z) + (4 - ε)) ≤ total A := by
  let K := ⋃ i, tsupport (X i).val
  have hc : IsCompact K := isCompact_iUnion (fun i => (X i).property.1.2.1)
  have hs : K ⊆ interior square := iUnion_subset fun i => (X i).property.2
  obtain ⟨Y,hy,hK,hf⟩ := Collar.exists_field hc hs hε
  refine (ENNReal.ofReal_le_ofReal (add_le_add_left hf _)).trans ?_
  rw [← div_partition ha hy, ← Finset.sum_add_distrib]
  let g (i : Fin 4) := (∫ z in A i, divergence (X i).val z) + ∫ z in A i, divergence Y z
  have hsum : ENNReal.ofReal (∑ i, g i) ≤ ∑ i, ENNReal.ofReal (g i) := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    exact ENNReal.ofReal_add_le.trans (add_le_add_right
      (ENNReal.ofReal_add_le.trans (add_le_add_right ENNReal.ofReal_add_le _)) _)
  refine hsum.trans (Finset.sum_le_sum fun i _ => ?_)
  have hx := (X i).property.1
  have hxy := test_field_sum hx hy (fun z hz => hK z (mem_iUnion.mpr ⟨i,hz⟩))
  unfold g
  rw [← integral_add (inside_integrable (continuous_div hx) (ha.contained i))
    (inside_integrable (continuous_div hy) (ha.contained i)), ← div_sum hx hy]
  exact le_iSup (fun Z : {Z : Plane → Plane // TestField Z} =>
    ENNReal.ofReal (∫ z in A i, divergence Z.val z)) ⟨_,hxy⟩

theorem real_flux_bound {A : Cells} (ha : Admissible A) (X : Fin 4 → InteriorTest) :
    ENNReal.ofReal (4 + ∑ i, ∫ z in A i, divergence (X i).val z) ≤ total A := by
  by_cases ht : total A = ∞
  · rw [ht]; exact le_top
  apply (ENNReal.ofReal_le_iff_le_toReal ht).mpr
  apply le_of_forall_pos_le_add
  intro ε hε
  have h := (ENNReal.ofReal_le_iff_le_toReal ht).mp (combined_flux ha X hε)
  linarith only [h]

def value (E : Set Plane) (X : InteriorTest) := ∫ z in E, divergence X.val z

theorem positive_choice (E : Set Plane) (X : InteriorTest) :
    ∃ Y : InteriorTest, 0 ≤ value E Y ∧ ENNReal.ofReal (value E X) = ENNReal.ofReal (value E Y) := by
  by_cases h : 0 ≤ value E X
  · exact ⟨X,h,rfl⟩
  have hz : value E zeroTest = 0 := by simp [value, zeroTest, divergence]
  exact ⟨zeroTest,hz.ge, by rw [ENNReal.ofReal_of_nonpos (le_of_not_ge h),hz,ENNReal.ofReal_zero]⟩

theorem positive_sum_bound {A : Cells} (ha : Admissible A) (X : Fin 4 → InteriorTest) :
    4 + ∑ i, ENNReal.ofReal (value (A i) (X i)) ≤ total A := by
  choose Y hn he using fun i => positive_choice (A i) (X i)
  simp_rw [he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i)]
  have h := real_flux_bound ha Y
  change ENNReal.ofReal (4 + ∑ i, value (A i) (Y i)) ≤ total A at h
  rwa [ENNReal.ofReal_add (by norm_num) (Finset.sum_nonneg fun i _ => hn i),
    ENNReal.ofReal_ofNat] at h

/-- A lower bound on the full cost for every admissible partition,
including arbitrary non-polygonal sets and infinite perimeters. -/
theorem outer_boundary {A : Cells} (ha : Admissible A) : 4 + relativeSum A ≤ total A := by
  letI : Nonempty InteriorTest := ⟨zeroTest⟩
  have hr (E : Set Plane) :
      relative E = ⨆ X : InteriorTest, ENNReal.ofReal (value E X) := rfl
  rw [relativeSum, Fin.sum_univ_four]
  simp only [hr, ENNReal.iSup_add, ENNReal.add_iSup]
  refine iSup_le fun x₃ => iSup_le fun x₂ => iSup_le fun x₁ => iSup_le fun x₀ => ?_
  have h := positive_sum_bound ha ![x₀,x₁,x₂,x₃]
  rw [Fin.sum_univ_four] at h
  exact h

end FourEqualAreas
