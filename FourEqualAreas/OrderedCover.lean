import FourEqualAreas.OrderLimit

/-! A polygonal cover may overlap. Choosing the first eligible color
gives a polygonal partition. Reversing all colors has the same property. -/
noncomputable section
open Set MeasureTheory Filter
namespace FourEqualAreas.Approx
open Arrangement Repair

structure PolySet (E : Set Plane) : Prop where
  measurable : MeasurableSet E
  contained : E ⊆ square
  arranged : ∃ (ι : Type) (_ : Fintype ι) (L : ι → Line) (p : (ι → Prop) → Prop),
    ∀ z ∈ square, z ∈ E ↔ p (answer L z)

structure Cover (E : Cells) : Prop where
  finite : ∀ i, PolySet (E i)
  covers : square ⊆ ⋃ i, E i

variable {E : Cells}

theorem Cover.reverse (h : Cover E) : Cover (backward E) := by
  refine ⟨fun i => h.finite i.rev,fun z hz => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (h.covers hz)
  exact mem_iUnion.mpr ⟨i.rev,by simpa only [backward,Fin.rev_rev]⟩

theorem eligible (E : Cells) (i : Fin 4) (z : Plane) :
    z ∈ prefer exclude E i ↔ z ∈ E i ∧ ∀ j, j < i → z ∉ E j := by
  fin_cases i <;>
    norm_num [prefer,exclude,Fin.forall_fin_succ,Fin.lt_def] <;> tauto

theorem Cover.tiling (h : Cover E) : Tiling (prefer exclude E) := by
  refine ⟨prefer_measurable (fun i => (h.finite i).measurable.nullMeasurableSet),
    fun i z hz => (h.finite i).contained ((eligible E i z).mp hz).1,?_,?_⟩
  · intro i j hn
    have he : prefer exclude E i ∩ prefer exclude E j = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro z ⟨hi,hj⟩
      rw [eligible] at hi hj
      rcases lt_or_gt_of_ne hn with hij|hji
      · exact hj.2 i hij hi.1
      · exact hi.2 j hji hj.1
    rw [he,measure_empty]
  · rw [diff_eq_empty.mpr _,measure_empty]
    intro z hz
    classical
    let I := Finset.univ.filter fun i => z ∈ E i
    obtain ⟨i,hi⟩ := mem_iUnion.mp (h.covers hz)
    have hn : I.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    refine mem_iUnion.mpr ⟨I.min' hn,(eligible _ _ _).mpr
      ⟨(Finset.mem_filter.mp (I.min'_mem hn)).2,fun j hj h' => ?_⟩⟩
    exact hj.not_ge (I.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩))

theorem Cover.polygon (h : Cover E) : polygonal (prefer exclude E) := by
  choose I ft L p he using fun i => (h.finite i).arranged
  letI (i : Fin 4) : Fintype (I i) := ft i
  let lines (a : Σ i, I i) := L a.1 a.2
  let test (u : (Σ i, I i) → Prop) (i : Fin 4) := p i (fun j => u ⟨i,j⟩)
  apply h.tiling.arranged lines (fun u i => test u i ∧ ∀ j, j < i → ¬ test u j)
  filter_upwards with z i
  by_cases hz : z ∈ square
  · have hh (j) : z ∈ E j ↔ test (answer lines z) j := he j z hz
    simp only [eligible,hh,hz,true_and]
  · exact iff_of_false (fun g => hz (h.tiling.contained i g)) (fun g => hz g.1)

theorem area_error {δ : ℝ} (h : Tiling E) (hd : 0 ≤ δ)
    (hu : ∀ i, volume.real (E i) ≤ 1/4 + δ) (i : Fin 4) :
    |volume.real (E i) - 1/4| ≤ 3*δ := by
  have hl := h.mass
  rw [Fin.sum_univ_four] at hl
  rw [abs_le]
  constructor
  · fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk] <;>
      linarith only [hu 0,hu 1,hu 2,hu 3,hl]
  · linarith only [hu i,hd]

theorem Cover.areas {δ : ℝ} (h : Cover E) (hd : 0 ≤ δ)
    (hu : ∀ i, volume.real (E i) ≤ 1/4 + δ) (i : Fin 4) :
    |volume.real (prefer exclude E i) - 1/4| ≤ 3*δ := by
  apply area_error h.tiling hd _ i
  intro j
  have hs : prefer exclude E j ⊆ E j := fun z hz => ((eligible E j z).mp hz).1
  exact (measureReal_mono hs (finite_area (h.finite j).contained)).trans (hu j)

theorem Cover.round {δ : ℝ} (h : Cover E) (hd : 0 ≤ δ)
    (hu : ∀ i, volume.real (E i) ≤ 1/4 + δ) :
    ∃ P, Tiling P ∧ polygonal P ∧ (∀ i, |volume.real (P i) - 1/4| ≤ 3*δ) ∧
      relativeSum P ≤ relativeSum E := by
  rcases order_bound (fun i => (h.finite i).measurable) (fun i => (h.finite i).contained) with hl|hr
  · exact ⟨_,h.tiling,h.polygon,h.areas hd hu,hl⟩
  · exact ⟨_,h.reverse.tiling,h.reverse.polygon,h.reverse.areas hd (fun i => hu i.rev),hr⟩

end FourEqualAreas.Approx
