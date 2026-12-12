import FourEqualAreas.Arc

/-! Exact Lebesgue area of all four cells, using vertical sections and symmetry. -/

noncomputable section
open MeasureTheory Real Set
open scoped ENNReal

namespace FourEqualAreas

def coords : Plane ≃ᵐ ℝ × ℝ :=
  (EuclideanSpace.measurableEquiv (Fin 2)).trans MeasurableEquiv.finTwoArrow

theorem coords_preserving : MeasurePreserving coords volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2))

def mirror : Plane ≃ᵐ Plane := (coords.trans MeasurableEquiv.prodComm).trans coords.symm

theorem mirror_preserving : MeasurePreserving mirror volume volume :=
  (coords_preserving.symm _).comp (Measure.measurePreserving_swap.comp coords_preserving)

@[simp] theorem mirror_zero (z : Plane) : mirror z 0 = z 1 := rfl
@[simp] theorem mirror_one (z : Plane) : mirror z 1 = z 0 := rfl

theorem square_iff (z : Plane) :
    z ∈ square ↔ z 0 ∈ Icc (0:ℝ) 1 ∧ z 1 ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact fun h => ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · exact h0
    · exact h1

theorem square_volume : volume square = 1 := by
  have e : square = coords ⁻¹' ((Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1)) := by
    ext z
    exact square_iff z
  rw [e, coords_preserving.measure_preimage_emb coords.measurableEmbedding]
  change (volume.prod volume) _ = _
  rw [Measure.prod_prod, Real.volume_Icc]
  simp

def diag : Set Plane := {z | z 1 = z 0}

theorem diag_null : volume diag = 0 := by
  have e : diag = coords ⁻¹' {p : ℝ × ℝ | p.2 = p.1} := rfl
  rw [e, coords_preserving.measure_preimage_emb coords.measurableEmbedding]
  change (volume.prod volume) _ = _
  rw [Measure.prod_apply (measurableSet_graph (f := fun t : ℝ => t) measurable_id)]
  have e' (x : ℝ) : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = p.1} = {x} := rfl
  simp_rw [e', measure_singleton]
  simp

def wedge : Set Plane := {z | z 0 ∈ Icc 0 tip ∧ z 1 ∈ Icc (z 0) (height (z 0))}

theorem wedge_measurable : MeasurableSet wedge :=
  coords.measurable (measurableSet_region_between_cc
    (f := fun t : ℝ => t) measurable_id height_continuous.measurable measurableSet_Icc)

theorem wedge_volume : volume wedge = ENNReal.ofReal (1 / 8) := by
  let R : Set (ℝ × ℝ) := {p | p.1 ∈ Icc 0 tip ∧ p.2 ∈ Icc p.1 (height p.1)}
  have hm : MeasurableSet R := measurableSet_region_between_cc
    (f := fun t : ℝ => t) measurable_id height_continuous.measurable measurableSet_Icc
  have e : wedge = coords ⁻¹' R := rfl
  rw [e, coords_preserving.measure_preimage hm.nullMeasurableSet]
  change (volume.prod volume) R = _
  rw [Measure.prod_apply hm]
  have slice : (fun x => volume (Prod.mk x ⁻¹' R)) =
      (Icc 0 tip).indicator (fun x => ENNReal.ofReal (height x - x)) := by
    funext x
    by_cases hx : x ∈ Icc 0 tip
    · have eq : Prod.mk x ⁻¹' R = Icc x (height x) := by
        ext y
        exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
      rw [eq, Real.volume_Icc, indicator_of_mem hx]
    · have eq : Prod.mk x ⁻¹' R = ∅ := Set.eq_empty_of_forall_notMem fun _ h => hx h.1
      rw [eq, measure_empty, indicator_of_notMem hx]
  rw [slice, lintegral_indicator measurableSet_Icc]
  have hint : IntegrableOn (fun x => height x - x) (Icc 0 tip) :=
    (height_continuous.sub continuous_id).integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Icc 0 tip)] (fun x => height x - x) :=
    (ae_restrict_iff' measurableSet_Icc).mpr
      (Filter.Eventually.of_forall fun _ hx => sub_nonneg.mpr (le_height hx))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le tip_pos.le, half_cap_integral]

theorem cap_swap (x y : ℝ) : inCap y x ↔ inCap x y := by
  unfold inCap
  rw [add_comm ((y + offset)^2), add_comm (y^2), and_comm]

theorem wedge_iff (z : Plane) : z ∈ wedge ↔ z ∈ candidate 0 ∧ z 0 ≤ z 1 := by
  change (z 0 ∈ Icc 0 tip ∧ z 1 ∈ Icc (z 0) (height (z 0))) ↔
    (z ∈ square ∧ inCap (z 0) (z 1)) ∧ z 0 ≤ z 1
  rw [square_iff]
  constructor
  · rintro ⟨hx, hy⟩
    have h1 := hy.2.trans (height_lt_one (z 0)).le
    exact ⟨⟨⟨⟨hx.1, hy.1.trans h1⟩, hx.1.trans hy.1, h1⟩,
      (cap_vertical hx.1 hy.1).2 ⟨hx, hy⟩⟩, hy.1⟩
  · rintro ⟨⟨⟨hx, _⟩, hc⟩, hxy⟩
    exact (cap_vertical hx.1 hxy).1 hc

theorem mirror_lower (z : Plane) : mirror z ∈ candidate 0 ↔ z ∈ candidate 0 := by
  change (mirror z ∈ square ∧ inCap (mirror z 0) (mirror z 1)) ↔
    z ∈ square ∧ inCap (z 0) (z 1)
  rw [square_iff, square_iff, mirror_zero, mirror_one, cap_swap]
  tauto

theorem lower_join : candidate 0 = wedge ∪ mirror ⁻¹' wedge := by
  ext z
  rw [mem_union, mem_preimage, wedge_iff, wedge_iff, mirror_lower, mirror_zero, mirror_one]
  exact ⟨fun h => (le_total (z 0) (z 1)).imp (And.intro h) (And.intro h),
    fun h => h.elim And.left And.left⟩

theorem wedges_null : volume (wedge ∩ mirror ⁻¹' wedge) = 0 := by
  apply measure_mono_null _ diag_null
  intro z hz
  exact le_antisymm ((wedge_iff (mirror z)).mp hz.2).2 ((wedge_iff z).mp hz.1).2

theorem lower_volume : volume (candidate 0) = (1 / 4 : ℝ≥0∞) := by
  have hd := wedges_null
  have hm := measure_union_add_inter (μ := volume) wedge (mirror.measurable wedge_measurable)
  rw [hd, add_zero, mirror_preserving.measure_preimage wedge_measurable.nullMeasurableSet,
    wedge_volume] at hm
  rw [lower_join, hm, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num [ENNReal.ofReal_div_of_pos]

def pt (x y : ℝ) : Plane := coords.symm (x,y)
@[simp] theorem pt_zero (x y : ℝ) : pt x y 0 = x := rfl
@[simp] theorem pt_one (x y : ℝ) : pt x y 1 = y := rfl

def turn : Plane ≃ᵐ Plane := MeasurableEquiv.subLeft (pt 1 1)
@[simp] theorem turn_zero (z : Plane) : turn z 0 = 1 - z 0 := rfl
@[simp] theorem turn_one (z : Plane) : turn z 1 = 1 - z 1 := rfl
@[simp] theorem turn_twice (z : Plane) : turn (turn z) = z := sub_sub_cancel _ _
@[simp] theorem mirror_twice (z : Plane) : mirror (mirror z) = z := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem turn_pt (x y : ℝ) : turn (pt x y) = pt (1-x) (1-y) := by
  ext i
  fin_cases i <;> rfl

theorem turn_preserving : MeasurePreserving turn volume volume := by
  change MeasurePreserving (fun z => pt 1 1 - z) volume volume
  simp only [sub_eq_add_neg]
  exact (measurePreserving_add_left volume _).comp
    (LinearIsometryEquiv.neg ℝ (E := Plane)).measurePreserving

theorem upper_turn : candidate 2 = turn ⁻¹' candidate 0 := by
  ext z
  change (z ∈ square ∧ inCap (1-z 0) (1-z 1)) ↔
    (turn z ∈ square ∧ inCap (1-z 0) (1-z 1))
  rw [square_iff, square_iff]
  apply and_congr_left
  intro _
  change (z 0 ∈ Icc (0:ℝ) 1 ∧ z 1 ∈ Icc (0:ℝ) 1) ↔
    (1-z 0 ∈ Icc (0:ℝ) 1 ∧ 1-z 1 ∈ Icc (0:ℝ) 1)
  simp only [mem_Icc]
  constructor <;> rintro ⟨⟨h1,h2⟩, h3,h4⟩ <;> constructor <;> constructor <;> linarith

theorem upper_volume : volume (candidate 2) = (1 / 4 : ℝ≥0∞) := by
  rw [upper_turn, turn_preserving.measure_preimage (candidate_measurable 0).nullMeasurableSet,
    lower_volume]

theorem residual_mirror : candidate 3 = (mirror ⁻¹' candidate 1) \ diag := by
  have hs (z : Plane) : mirror z ∈ square ↔ z ∈ square := by
    rw [square_iff, square_iff, mirror_zero, mirror_one, and_comm]
  have hl (z : Plane) : mirror z ∈ lower ↔ z ∈ lower := cap_swap _ _
  have hu (z : Plane) : mirror z ∈ upper ↔ z ∈ upper := cap_swap _ _
  ext z
  change (((z ∈ square ∧ z ∉ lower) ∧ z ∉ upper) ∧ ¬ z 1 ≤ z 0) ↔
    ((((mirror z ∈ square ∧ mirror z ∉ lower) ∧ mirror z ∉ upper) ∧ z 0 ≤ z 1) ∧
    ¬ z 1 = z 0)
  rw [hs, hl, hu, not_le, and_assoc, lt_iff_le_and_ne, ne_comm]
  tauto

theorem residual_volumes : volume (candidate 3) = volume (candidate 1) := by
  have e := residual_mirror
  rw [e, measure_diff_null diag_null, mirror_preserving.measure_preimage
    (candidate_measurable 1).nullMeasurableSet]

theorem residual_volume : volume (candidate 1) = (1 / 4 : ℝ≥0∞) := by
  have hsum : (∑ i, volume (candidate i)) = 1 := by
    have hv := measure_iUnion (μ := volume) (f := candidate)
      (fun _ _ h => disjoint_iff_inter_eq_empty.mpr (candidate_disjoint h)) candidate_measurable
    rw [tsum_fintype, candidate_covers, square_volume] at hv
    exact hv.symm
  rw [Fin.sum_univ_four, lower_volume, upper_volume, residual_volumes] at hsum
  have hfin : volume (candidate 1) ≠ ∞ :=
    measure_ne_top_of_subset (candidate_subset 1) (by rw [square_volume]; simp)
  apply (ENNReal.toReal_eq_toReal hfin (by finiteness)).mp
  have h := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (by finiteness) hfin,
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) hfin] at h
  norm_num [ENNReal.toReal_div] at h ⊢
  linarith

/-- The proposed partition is admissible, with no geometric assumptions. -/
theorem candidate_admissible : Admissible candidate := by
  apply candidate_admissible_iff.mpr
  intro i
  fin_cases i
  · exact lower_volume
  · exact residual_volume
  · exact upper_volume
  · exact residual_volumes.trans residual_volume

end FourEqualAreas
