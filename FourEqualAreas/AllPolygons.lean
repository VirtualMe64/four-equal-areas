import FourEqualAreas.CleanTile
import FourEqualAreas.Bridge

/-! Eliminate all corner assumptions by area-preserving replacements in
small squares. The proof works even when many interfaces end at a vertex. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace FourEqualAreas
open Repair Lower

variable {A : Cells}

theorem Admissible.tiling (h : Admissible A) : Tiling A :=
  ⟨h.measurable,h.contained,h.overlap,h.cover⟩

theorem Admissible.quarter (h : Admissible A) (i : Fin 4) :
    volume.real (A i) = 1/4 := by
  rw [Measure.real_def,h.area]
  norm_num

theorem Repair.Tiling.admissible (h : Tiling A) (hv : ∀ i, volume.real (A i) = 1/4) :
    Admissible A := by
  refine ⟨h.measurable,h.contained,fun i => ?_,h.overlap,h.cover⟩
  rw [← ENNReal.ofReal_toReal (finite_area (h.contained i)),← Measure.real_def,hv,
    ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

theorem Repair.Tiling.mass (h : Tiling A) : ∑ i, volume.real (A i) = 1 := by
  have he := h.area_sum (Subset.refl square) square_compact.isClosed.measurableSet
  simp_rw [inter_eq_self_of_subset_left (h.contained _)] at he
  rw [he,Measure.real_def,square_volume,ENNReal.toReal_one]

theorem Repair.clean_some (ha : Admissible A) (hp : polygonal A) (F : Finset Idx)
    (ε : ℝ) (hε : 0 < ε) : ∃ P : Cells, Admissible P ∧ polygonal P ∧
    (∀ k ∈ F, cleanAt P (corner k)) ∧ total P ≤ total A + ENNReal.ofReal ε := by
  induction F using Finset.induction_on generalizing ε with
  | empty => exact ⟨A,ha,hp,by simp,le_self_add⟩
  | @insert k F _ ih =>
    have he := half_pos hε
    obtain ⟨P,hP,hP',hc,ht⟩ := ih _ he
    obtain ⟨K,hk,hcost⟩ := Bands.cost
    obtain ⟨B,hs,hz⟩ := corner_tile k (lt_min one_pos (div_pos he hk)) (min_le_left _ _)
    let R := original hP.tiling B
    refine ⟨R.fill P,(R.tiling hP.tiling).admissible ?_,R.polygon hP.tiling hP',?_,?_⟩
    · intro i
      rw [R.area hP.tiling,hP.quarter]
      exact sub_add_cancel _ _
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact R.cleans P (corner_coordinates _) hz
      · exact R.keeps (corner_coordinates j) (hc j hj)
    · have hb : K*B.s ≤ ε/2 := by
        rw [mul_comm,← le_div_iff₀ hk,hs]
        exact min_le_right _ _
      refine (hcost R hP.tiling).trans ((add_le_add ht (ENNReal.ofReal_le_ofReal hb)).trans ?_)
      rw [add_assoc,← ENNReal.ofReal_add he.le he.le,add_halves]

theorem polygonal.clean (hp : polygonal A) (ha : Admissible A) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Cells, PolygonPartition P ∧ total P ≤ total A + ENNReal.ofReal ε := by
  obtain ⟨P,h,h',hc,ht⟩ := clean_some ha hp Finset.univ ε hε
  refine ⟨P,⟨h,h',?_⟩,ht⟩
  intro z hz
  obtain ⟨k,rfl⟩ := corner_list z hz
  exact hc k (Finset.mem_univ _)

/-- The sharp lower bound for all equal-area polygonal partitions,
including partitions cut by interfaces at the corners. -/
theorem polygonal_lower_bound (ha : Admissible A) (hp : polygonal A) :
    ENNReal.ofReal target ≤ total A := by
  by_cases hf : total A = ∞
  · rw [hf]; exact le_top
  apply (ENNReal.ofReal_le_iff_le_toReal hf).mpr
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨P,hP,hc⟩ := hp.clean ha ε hε
  rw [← ENNReal.ofReal_toReal hf,← ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le] at hc
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg hε.le)).mp
    ((polygonal_bound hP).trans hc)

end FourEqualAreas
