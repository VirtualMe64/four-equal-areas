import FourEqualAreas.RectCost

/-! Refill a tile by vertical strips of prescribed areas. Empty strips
are allowed. Their common boundary lines have zero area. -/
noncomputable section
open Set MeasureTheory Real
open scoped ENNReal
namespace FourEqualAreas.Repair

structure Bands (B : Tile) where
  m : Fin 4 → ℝ
  nonneg : ∀ i, 0 ≤ m i
  sum : ∑ i, m i = B.s^2

namespace Bands
variable {B : Tile} (R : Bands B)

def lo (i : Fin 4) := B.x + (∑ j ∈ Finset.Iio i, R.m j)/B.s
def hi (i : Fin 4) := B.x + (∑ j ∈ Finset.Iic i, R.m j)/B.s
def strip (i : Fin 4) := rect (R.lo i) (R.hi i) B.y (B.y+B.s)

theorem width (i : Fin 4) : R.hi i - R.lo i = R.m i / B.s := by
  unfold hi lo
  have he : Finset.Iic i = insert i (Finset.Iio i) := by
    ext j; simp [le_iff_eq_or_lt]
  rw [add_sub_add_left_eq_sub,← sub_div,he,Finset.sum_insert
    (by simp),add_sub_cancel_right]

theorem left (i : Fin 4) : B.x ≤ R.lo i :=
  le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun j _ => R.nonneg j) B.pos.le)

theorem right (i : Fin 4) : R.hi i ≤ B.x+B.s := by
  apply add_le_add le_rfl
  rw [div_le_iff₀ B.pos,← sq,← R.sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => R.nonneg j)

theorem ordered (i : Fin 4) : R.lo i ≤ R.hi i :=
  sub_nonneg.mp ((R.width i).symm ▸ div_nonneg (R.nonneg i) B.pos.le)

theorem before {i j : Fin 4} (h : i < j) : R.hi i ≤ R.lo j := by
  apply add_le_add le_rfl
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun k _ _ => R.nonneg k)) B.pos.le
  exact fun k hk => Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hk).trans_lt h)

theorem inside (i : Fin 4) : R.strip i ⊆ B.region :=
  fun _ hz => ⟨⟨(R.left i).trans hz.1.1,hz.1.2.trans (R.right i)⟩,hz.2⟩

theorem measurable (i : Fin 4) : MeasurableSet (R.strip i) :=
  (rect_closed _ _ _ _).measurableSet

theorem volume_strip (i : Fin 4) : volume (R.strip i) = ENNReal.ofReal (R.m i) := by
  rw [strip,rect_volume,R.width,add_sub_cancel_left,
    ← ENNReal.ofReal_mul (div_nonneg (R.nonneg i) B.pos.le),div_mul_cancel₀ _ B.pos.ne']

theorem overlap {i j : Fin 4} (h : i ≠ j) : volume (R.strip i ∩ R.strip j) = 0 := by
  have aux (i j : Fin 4) (h : i < j) : volume (R.strip i ∩ R.strip j) = 0 := by
    have hs : R.strip i ∩ R.strip j ⊆ rect (R.hi i) (R.hi i) B.y (B.y+B.s) :=
      fun z hz => ⟨⟨(R.before h).trans hz.2.1.1,hz.1.1.2⟩,hz.1.2⟩
    exact measure_mono_null hs (by simp [rect_volume])
  rcases lt_or_gt_of_ne h with h|h
  · exact aux _ _ h
  · rw [inter_comm]; exact aux _ _ h

theorem union_volume : volume (⋃ i, R.strip i) = volume B.region := by
  rw [measure_iUnion₀ (f := R.strip) (μ := volume) (fun i j h => R.overlap h) (fun i => (R.measurable i).nullMeasurableSet),tsum_fintype]
  simp_rw [R.volume_strip]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => R.nonneg i),R.sum,← B.area,
    Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top_of_subset B.inside square_compact.measure_lt_top.ne)]

end Bands
end FourEqualAreas.Repair
