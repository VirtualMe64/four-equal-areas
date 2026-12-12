import FourEqualAreas.Sections

/-! Signed boundary integrals. The diagonal and square sides are oriented
consistently across the two reference regions, so internal cuts cancel. -/

noncomputable section
open MeasureTheory Real Set

namespace FourEqualAreas.FluxField

def side (F : FluxField) (a b : ℝ) := ∫ y in a..b, F.u (pt 0 y)
def diagonal (F : FluxField) (a b : ℝ) := ∫ x in a..b, F.u (pt x x) - F.w (pt x x)
def arc (F : FluxField) := (∫ x in (0:ℝ)..tip, F.w (pt x (height x))) +
  ∫ y in tip..edge, F.u (pt (invHeight y) y)

theorem side_add (F : FluxField) (a b d : ℝ) :
    F.side a b + F.side b d = F.side a d := by
  have hc : Continuous (fun x => F.u (pt 0 x)) := F.cu.comp (continuous_pt continuous_const continuous_id)
  exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)

theorem diagonal_add (F : FluxField) (a b d : ℝ) :
    F.diagonal a b + F.diagonal b d = F.diagonal a d := by
  have hc : Continuous (fun x => F.u (pt x x) - F.w (pt x x)) :=
    (F.cu.sub F.cw).comp (continuous_pt continuous_id continuous_id)
  exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)

theorem diagonal_swap (F : FluxField) (a b : ℝ) :
    F.swap.diagonal a b = -F.diagonal a b := by
  unfold diagonal
  rw [← intervalIntegral.integral_neg]
  simp only [neg_sub]
  rfl

theorem diagonal_rotate (F : FluxField) (a b : ℝ) :
    F.rotate.diagonal a b = -F.diagonal (1-b) (1-a) := by
  unfold diagonal
  rw [← intervalIntegral.integral_comp_sub_left (fun x => F.u (pt x x) - F.w (pt x x)) 1,
    ← intervalIntegral.integral_neg]
  simp only [rotate, turn_pt, neg_sub_neg, neg_sub]

theorem side_rotate (F : FluxField) :
    F.rotate.side 0 1 = -(∫ x in (0:ℝ)..1, F.u (pt 1 x)) := by
  simp only [side, rotate, turn_pt, sub_zero, intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_comp_sub_left (fun x => F.u (pt 1 x)) 1, sub_self, sub_zero]

theorem flux_triangle (F : FluxField) :
    F.flux triangle = -F.diagonal 0 1 - F.swap.side 0 1 - F.rotate.side 0 1 := by
  have hh := F.horizontal (l := id) (h := fun _ => 1) triangle_subset triangle_measurable
    zero_le_one triangle_horizontal (fun _ hx => hx.2)
  have hv := F.vertical (l := fun _ => 0) (h := id) triangle_subset triangle_measurable
    zero_le_one triangle_vertical (fun _ hx => hx.1)
  have hd : Continuous (fun x : ℝ => pt x x) := continuous_pt continuous_id continuous_id
  have h1 : Continuous (fun x : ℝ => pt 1 x) := continuous_pt continuous_const continuous_id
  have h0 : Continuous (fun x : ℝ => pt x 0) := continuous_pt continuous_id continuous_const
  simp only [id_eq] at hh hv
  rw [flux_split _ triangle_subset, hh, hv, side_rotate, diagonal, side]
  change _ = -(∫ x in (0:ℝ)..1, F.u (pt x x) - F.w (pt x x)) -
    (∫ x in (0:ℝ)..1, F.w (pt x 0)) - _
  erw [intervalIntegral.integral_sub ((F.cu.comp h1).intervalIntegrable _ _)
        ((F.cu.comp hd).intervalIntegrable _ _),
      intervalIntegral.integral_sub ((F.cw.comp hd).intervalIntegrable _ _)
        ((F.cw.comp h0).intervalIntegrable _ _),
      intervalIntegral.integral_sub ((F.cu.comp hd).intervalIntegrable _ _)
        ((F.cw.comp hd).intervalIntegrable _ _)]
  simp only [Function.comp_def]
  ring

theorem split_width (F : FluxField) :
    (∫ x in (0:ℝ)..edge, F.u (pt (width x) x)) =
    (∫ x in (0:ℝ)..tip, F.u (pt x x)) + ∫ x in tip..edge, F.u (pt (invHeight x) x) := by
  have hc : Continuous (fun x => F.u (pt (width x) x)) :=
    F.cu.comp (continuous_pt width_continuous continuous_id)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 tip)
    (hc.intervalIntegrable tip edge)]
  congr 1
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le tip_pos.le]
    intro x hx
    simp only [width_left hx]
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le tip_le_edge]
    intro x hx
    simp only [width_right hx]

theorem flux_wedge (F : FluxField) :
    F.flux wedge = F.arc + F.diagonal 0 tip - F.side 0 edge := by
  have hh := F.horizontal (l := fun _ => 0) (h := width) wedge_subset wedge_measurable
    edge_pos.le wedge_horizontal (fun _ hx => width_nonneg hx)
  have hv := F.vertical (l := id) (h := height) wedge_subset wedge_measurable
    tip_pos.le (fun _ _ => Iff.rfl) (fun _ hx => le_height hx)
  have hw : Continuous (fun x => F.u (pt (width x) x)) :=
    F.cu.comp (continuous_pt width_continuous continuous_id)
  have h0 : Continuous (fun x => F.u (pt 0 x)) :=
    F.cu.comp (continuous_pt continuous_const continuous_id)
  have hh' : Continuous (fun x => F.w (pt x (height x))) :=
    F.cw.comp (continuous_pt continuous_id height_continuous)
  have du : Continuous (fun x => F.u (pt x x)) :=
    F.cu.comp (continuous_pt continuous_id continuous_id)
  have dw : Continuous (fun x => F.w (pt x x)) :=
    F.cw.comp (continuous_pt continuous_id continuous_id)
  simp only [id_eq] at hv
  rw [flux_split _ wedge_subset, hh, hv, arc, diagonal, side,
    intervalIntegral.integral_sub (hw.intervalIntegrable _ _) (h0.intervalIntegrable _ _),
    intervalIntegral.integral_sub (hh'.intervalIntegrable _ _) (dw.intervalIntegrable _ _),
    intervalIntegral.integral_sub (du.intervalIntegrable _ _) (dw.intervalIntegrable _ _),
    split_width]
  ring

end FourEqualAreas.FluxField
