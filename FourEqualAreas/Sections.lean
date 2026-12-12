import FourEqualAreas.Slices

/-! Horizontal and vertical sections of the cap and the half-square. -/

noncomputable section
open MeasureTheory Real Set

namespace FourEqualAreas

def edge : ℝ := radius - offset
def invHeight (x : ℝ) : ℝ := ordinate (x + offset)
def width (x : ℝ) : ℝ := min x (invHeight x)

theorem invHeight_continuous : Continuous invHeight :=
  ordinate_continuous.comp (continuous_id.add continuous_const)

theorem width_continuous : Continuous width := continuous_id.min invHeight_continuous

theorem tip_le_edge : tip ≤ edge := by
  unfold edge
  nlinarith only [tip_on_arcs, radius_pos, sq_nonneg tip]

theorem edge_lt_one : edge < 1 := by
  simpa [height, ordinate, Real.sqrt_sq radius_pos.le, edge] using height_lt_one 0

theorem edge_pos : 0 < edge := tip_pos.trans_le tip_le_edge

theorem width_left {x : ℝ} (hx : x ∈ Icc 0 tip) : width x = x := by
  apply min_eq_left
  apply Real.le_sqrt_of_sq_le
  nlinarith only [tip_on_arcs, pow_le_pow_left₀ hx.1 hx.2 2,
    mul_le_mul_of_nonneg_right hx.2 offset_pos.le]

theorem width_right {x : ℝ} (hx : x ∈ Icc tip edge) : width x = invHeight x := by
  apply min_eq_right
  apply (Real.sqrt_le_left (tip_pos.le.trans hx.1)).mpr
  nlinarith only [tip_on_arcs, pow_le_pow_left₀ tip_pos.le hx.1 2,
    mul_le_mul_of_nonneg_right hx.1 offset_pos.le]

theorem width_nonneg {x : ℝ} (hx : x ∈ Icc 0 edge) : 0 ≤ width x :=
  le_min hx.1 (Real.sqrt_nonneg _)

theorem wedge_subset : wedge ⊆ square :=
  fun z hz => candidate_subset 0 ((wedge_iff z).mp hz).1

theorem wedge_horizontal (x y : ℝ) :
    pt y x ∈ wedge ↔ x ∈ Icc 0 edge ∧ y ∈ Icc 0 (width x) := by
  rw [wedge_iff]
  change ((pt y x ∈ square ∧ inCap y x) ∧ y ≤ x) ↔ _
  rw [square_iff, pt_zero, pt_one]
  constructor
  · rintro ⟨⟨⟨hy,hx⟩, hc⟩, hyx⟩
    refine ⟨⟨hx.1, ?_⟩, hy.1, le_min hyx ?_⟩
    · unfold edge
      nlinarith only [hc.2, sq_nonneg y, radius_pos]
    · apply Real.le_sqrt_of_sq_le
      linarith only [hc.2]
  · rintro ⟨hx,hy,hw⟩
    obtain ⟨hyx, hi⟩ := le_min_iff.mp hw
    have hx1 := hx.2.trans edge_lt_one.le
    have hxs : (x + offset)^2 ≤ radius^2 :=
      pow_le_pow_left₀ (add_nonneg hx.1 offset_pos.le) (le_sub_iff_add_le.mp hx.2) 2
    have hs := pow_le_pow_left₀ hy hi 2
    unfold invHeight ordinate at hs
    rw [Real.sq_sqrt (sub_nonneg.mpr hxs)] at hs
    refine ⟨⟨⟨⟨hy, hyx.trans hx1⟩, hx.1, hx1⟩, ?_, ?_⟩, hyx⟩
    · nlinarith only [hs, mul_le_mul_of_nonneg_right hyx offset_pos.le]
    · linarith only [hs]

def triangle := square ∩ right

theorem triangle_subset : triangle ⊆ square := inter_subset_left

theorem triangle_measurable : MeasurableSet triangle :=
  square_measurable.inter (measurableSet_le
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).measurable
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable)

theorem triangle_vertical (x y : ℝ) :
    pt x y ∈ triangle ↔ x ∈ Icc 0 1 ∧ y ∈ Icc 0 x := by
  change (pt x y ∈ square ∧ y ≤ x) ↔ _
  rw [square_iff, pt_zero, pt_one]
  exact ⟨fun ⟨⟨hx,hy⟩,hyx⟩ => ⟨hx,hy.1,hyx⟩,
    fun ⟨hx,hy⟩ => ⟨⟨hx,hy.1,hy.2.trans hx.2⟩,hy.2⟩⟩

theorem triangle_horizontal (x y : ℝ) :
    pt y x ∈ triangle ↔ x ∈ Icc 0 1 ∧ y ∈ Icc x 1 := by
  change (pt y x ∈ square ∧ x ≤ y) ↔ _
  rw [square_iff, pt_zero, pt_one]
  exact ⟨fun ⟨⟨hy,hx⟩,hxy⟩ => ⟨hx,hxy,hy.2⟩,
    fun ⟨hx,hy⟩ => ⟨⟨⟨hx.1.trans hy.1,hy.2⟩,hx⟩,hy.1⟩⟩

end FourEqualAreas
