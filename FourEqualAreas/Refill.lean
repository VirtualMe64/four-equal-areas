import FourEqualAreas.Bands

/-! A local replacement for partitions whose volumes may be approximate.
Track actual area changes, equality off the tile and total perimeter. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace FourEqualAreas.Repair

structure Tiling (A : Cells) : Prop where
  measurable : ∀ i, NullMeasurableSet (A i) volume
  contained : ∀ i, A i ⊆ square
  overlap : ∀ i j, i ≠ j → volume (A i ∩ A j) = 0
  cover : volume (square \ ⋃ i, A i) = 0

theorem finite_area {E : Set Plane} (h : E ⊆ square) : volume E ≠ ∞ :=
  measure_ne_top_of_subset h square_compact.measure_lt_top.ne

theorem Tile.measurable (B : Tile) : MeasurableSet B.region := (rect_closed _ _ _ _).measurableSet

variable {A : Cells} {B : Tile}

theorem Tiling.area_sum (h : Tiling A) {E : Set Plane} (hs : E ⊆ square) (hm : MeasurableSet E) :
    ∑ i, volume.real (A i ∩ E) = volume.real E := by
  have he : E =ᵐ[volume] ⋃ i, A i ∩ E := by
    rw [ae_eq_set,← iUnion_inter]
    refine ⟨measure_mono_null ?_ h.cover,by rw [diff_eq_empty.mpr inter_subset_right,measure_empty]⟩
    exact fun _ hx => ⟨hs hx.1,fun g => hx.2 ⟨g,hx.1⟩⟩
  have hd : Pairwise (Function.onFun (AEDisjoint volume) fun i => A i ∩ E) := by
    intro i j hn
    change volume ((A i ∩ E) ∩ (A j ∩ E)) = 0
    refine measure_mono_null ?_ (h.overlap i j hn)
    exact fun _ hx => ⟨hx.1.1,hx.2.1⟩
  rw [Measure.real_def,measure_congr he,measure_iUnion₀ hd
    (fun i => (h.measurable i).inter hm.nullMeasurableSet),tsum_fintype,
    ENNReal.toReal_sum (fun i _ => finite_area (inter_subset_right.trans hs))]
  rfl

def original (h : Tiling A) (B : Tile) : Bands B where
  m i := volume.real (A i ∩ B.region)
  nonneg _ := measureReal_nonneg
  sum := (h.area_sum B.inside B.measurable).trans B.area

namespace Bands
variable (R : Bands B)
def fill (A : Cells) : Cells := fun i => (A i \ B.region) ∪ R.strip i

theorem outside (A : Cells) (i : Fin 4) {z : Plane} (h : z ∉ B.region) :
    z ∈ R.fill A i ↔ z ∈ A i := by
  exact ⟨fun hz => hz.elim (fun g => g.1) (fun g => (h (R.inside i g)).elim),
    fun hz => Or.inl ⟨hz,h⟩⟩

theorem tiling (ha : Tiling A) : Tiling (R.fill A) := by
  refine ⟨fun i => ((ha.measurable i).diff B.measurable.nullMeasurableSet).union
    (R.measurable i).nullMeasurableSet,
    fun i => union_subset (diff_subset.trans (ha.contained i)) ((R.inside i).trans B.inside),?_,?_⟩
  · intro i j hn
    refine measure_mono_null ?_ (measure_union_null (ha.overlap i j hn) (R.overlap hn))
    rintro z ⟨hz,hz'⟩
    by_cases h : z ∈ B.region
    · exact Or.inr ⟨hz.resolve_left (fun g => g.2 h),hz'.resolve_left (fun g => g.2 h)⟩
    · exact Or.inl ⟨(R.outside _ _ h).mp hz,(R.outside _ _ h).mp hz'⟩
  · have hs : (⋃ i, R.strip i) ⊆ B.region := iUnion_subset R.inside
    have hm : volume (B.region \ ⋃ i, R.strip i) = 0 := by
      rw [measure_diff hs (MeasurableSet.iUnion R.measurable).nullMeasurableSet
        (finite_area (hs.trans B.inside)),R.union_volume,tsub_self]
    refine measure_mono_null ?_ (measure_union_null ha.cover hm)
    rintro z ⟨hz,hz'⟩
    by_cases h : z ∈ B.region
    · right
      refine ⟨h,fun g => ?_⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp g
      exact hz' (mem_iUnion.mpr ⟨i,Or.inr hi⟩)
    · left
      refine ⟨hz,fun g => ?_⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp g
      exact hz' (mem_iUnion.mpr ⟨i,Or.inl ⟨hi,h⟩⟩)

theorem area (ha : Tiling A) (i : Fin 4) :
    volume.real (R.fill A i) = volume.real (A i) - (original ha B).m i + R.m i := by
  have hd : Disjoint (A i \ B.region) (R.strip i) :=
    disjoint_left.mpr fun _ hx hy => hx.2 (R.inside i hy)
  rw [fill,measureReal_union hd (R.measurable i) (finite_area (diff_subset.trans (ha.contained i)))
    (finite_area ((R.inside i).trans B.inside))]
  have hr : volume.real (R.strip i) = R.m i := by
    rw [Measure.real_def,R.volume_strip,ENNReal.toReal_ofReal (R.nonneg i)]
  rw [hr]
  have he := measureReal_inter_add_diff B.measurable (finite_area (ha.contained i))
  change _ = volume.real (A i) - volume.real (A i ∩ B.region) + _
  linarith only [he]

theorem cost : ∃ K : ℝ, 0 < K ∧ ∀ {B : Tile} (R : Bands B) {A : Cells}, Tiling A →
    total (R.fill A) ≤ total A + ENNReal.ofReal (K*B.s) := by
  obtain ⟨K,hk,h⟩ := paste_cost
  refine ⟨4*K,by positivity,?_⟩
  intro B R A ha
  have he (i : Fin 4) := h B (A i) (ha.contained i) _ _ (R.left i) (R.ordered i) (R.right i)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,total,
    mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num

end Bands
end FourEqualAreas.Repair
