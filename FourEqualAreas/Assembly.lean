import FourEqualAreas.ArcFlux

/-! Reassemble the cells. Two reflected wedges form a cap. Removing two
opposite wedges from a half-square leaves the other type of cell. -/

noncomputable section
open MeasureTheory Real Set

namespace FourEqualAreas

theorem mirror_wedge (z : Plane) :
    z ∈ mirror ⁻¹' wedge ↔ z ∈ candidate 0 ∧ z ∈ right := by
  rw [mem_preimage, wedge_iff, mirror_lower, mirror_zero, mirror_one]
  rfl

theorem turn_wedge (z : Plane) :
    z ∈ turn ⁻¹' wedge ↔ z ∈ candidate 2 ∧ z ∈ right := by
  rw [mem_preimage, wedge_iff, turn_zero, turn_one, sub_le_sub_iff_left, upper_turn]
  rfl

theorem triangle_pieces :
    triangle = (candidate 1 ∪ mirror ⁻¹' wedge) ∪ turn ⁻¹' wedge := by
  ext z
  rw [mem_union, mem_union, mirror_wedge, turn_wedge]
  change (z ∈ square ∧ z ∈ right) ↔
    ((((z ∈ square ∧ z ∉ lower) ∧ z ∉ upper) ∧ z ∈ right) ∨
      ((z ∈ square ∧ z ∈ lower) ∧ z ∈ right)) ∨
      ((z ∈ square ∧ z ∈ upper) ∧ z ∈ right)
  tauto

theorem pieces_disjoint {i j : Fin 4} (hne : i ≠ j) :
    Disjoint (candidate i) (candidate j) :=
  disjoint_iff_inter_eq_empty.mpr (candidate_disjoint hne)

namespace FluxField

theorem flux_congr (F : FluxField) {S T : Set Plane} (h : S =ᵐ[volume] T) :
    F.flux S = F.flux T := setIntegral_congr_set h

theorem flux_lower (F : FluxField) :
    F.flux (candidate 0) = F.arc + F.swap.arc - F.side 0 edge - F.swap.side 0 edge := by
  have hs : mirror ⁻¹' wedge ⊆ square :=
    fun z hz => candidate_subset 0 ((mirror_wedge z).mp hz).1
  have h : (wedge \ mirror ⁻¹' wedge) =ᵐ[volume] wedge := diff_ae_eq_self.mpr wedges_null
  have hj : candidate 0 = (wedge \ mirror ⁻¹' wedge) ∪ mirror ⁻¹' wedge := by
    rw [lower_join]
    ext
    simp only [mem_union, mem_diff]
    tauto
  have hd : Disjoint (wedge \ mirror ⁻¹' wedge) (mirror ⁻¹' wedge) :=
    Set.disjoint_left.mpr fun _ ha hb => ha.2 hb
  rw [hj, F.flux_union (diff_subset.trans wedge_subset) hs hd (mirror.measurable wedge_measurable),
    F.flux_congr h, flux_swap, flux_wedge, flux_wedge, diagonal_swap]
  ring

theorem triangle_sum (F : FluxField) :
    F.flux triangle = F.flux (candidate 1) + F.swap.flux wedge + F.rotate.flux wedge := by
  have hm : mirror ⁻¹' wedge ⊆ candidate 0 := fun z hz => ((mirror_wedge z).mp hz).1
  have ht : turn ⁻¹' wedge ⊆ candidate 2 := fun z hz => ((turn_wedge z).mp hz).1
  have d : Disjoint (candidate 1) (mirror ⁻¹' wedge) :=
    (pieces_disjoint (by decide : (1 : Fin 4) ≠ 0)).mono_right hm
  have e : Disjoint (candidate 1 ∪ mirror ⁻¹' wedge) (turn ⁻¹' wedge) := by
    apply disjoint_union_left.mpr
    exact ⟨(pieces_disjoint (by decide : (1 : Fin 4) ≠ 2)).mono_right ht,
      (pieces_disjoint (by decide : (0 : Fin 4) ≠ 2)).mono hm ht⟩
  have hs := hm.trans (candidate_subset 0)
  rw [triangle_pieces, flux_union _ (union_subset (candidate_subset 1) hs)
    (ht.trans (candidate_subset 2)) e (turn.measurable wedge_measurable),
    flux_union _ (candidate_subset 1) hs d (mirror.measurable wedge_measurable),
    flux_swap, flux_turn]

theorem flux_residual (F : FluxField) :
    F.flux (candidate 1) = -F.diagonal tip (1-tip) - F.swap.side edge 1 -
      F.rotate.side edge 1 - F.swap.arc - F.rotate.arc := by
  have h := F.triangle_sum
  rw [flux_triangle, flux_wedge, flux_wedge, diagonal_swap, diagonal_rotate, sub_zero] at h
  linarith only [h, F.diagonal_add 0 tip (1-tip), F.diagonal_add 0 (1-tip) 1,
    F.swap.side_add 0 edge 1, F.rotate.side_add 0 edge 1]

theorem flux_cap_le (F : FluxField) :
    F.flux (candidate 0) ≤ 2 * edge + 2 * (radius * α) := by
  rw [flux_lower]
  linarith only [(abs_le.mp F.arc_bound).2, (abs_le.mp F.swap.arc_bound).2,
    (abs_le.mp (F.side_bound edge_pos.le)).1, (abs_le.mp (F.swap.side_bound edge_pos.le)).1]

theorem flux_residual_le (F : FluxField) :
    F.flux (candidate 1) ≤ gap + 2 * (1-edge) + 2 * (radius * α) := by
  rw [flux_residual]
  linarith only [(abs_le.mp F.diagonal_bound).1, (abs_le.mp F.swap.arc_bound).1,
    (abs_le.mp F.rotate.arc_bound).1, (abs_le.mp (F.swap.side_bound edge_lt_one.le)).1,
    (abs_le.mp (F.rotate.side_bound edge_lt_one.le)).1]

end FluxField
end FourEqualAreas
