import FourEqualAreas.Incidence

/-! Coverage almost everywhere and regularity force a second color at each
point of the interior frontier of a component. -/

noncomputable section
open Set MeasureTheory Filter

namespace FourEqualAreas

namespace Division

def region {E : Set Plane} (D : Division E) := ⋃ j, D.part j

theorem region_open {E : Set Plane} (D : Division E) : IsOpen D.region :=
  isOpen_iUnion D.opened

theorem part_subset {E : Set Plane} (D : Division E) (j : Fin D.color.n) :
    D.part j ⊆ D.region := subset_iUnion _ j

theorem outside_region {E : Set Plane} (D : Division E) {j : Fin D.color.n} {x : Plane}
    (hx : x ∈ frontier (D.part j)) : x ∉ D.region := by
  intro h
  obtain ⟨k,hk⟩ := mem_iUnion.mp h
  by_cases hn : j = k
  · subst k
    exact hx.2 (interior_maximal (Subset.refl _) (D.opened j) hk)
  · exact disjoint_left.mp ((D.disjoint hn).closure_left (D.opened k)) hx.1 hk

variable {A : Cells} (D : ∀ i, Division (A i))

theorem colors_disjoint (ha : Admissible A) {i k : Fin 4} (hne : i ≠ k) :
    Disjoint (D i).region (D k).region := by
  have he : ((D i).region ∩ (D k).region : Set Plane) =ᵐ[volume] (A i ∩ A k : Set Plane) := by
    filter_upwards [(D i).cover,(D k).cover] with z hi hk
    exact congrArg₂ And hi hk
  have hn := (measure_congr he).trans (ha.overlap i k hne)
  apply disjoint_left.mpr
  intro z hi hk
  exact ((D i).region_open.inter (D k).region_open).measure_pos volume ⟨z,hi,hk⟩ |>.ne' hn

theorem cover_closure (ha : Admissible A) :
    interior square ⊆ ⋃ i, closure (D i).region := by
  rw [← closure_iUnion_of_finite]
  apply Arrangement.open_le_closure isOpen_interior
  have hu : square ≤ᵐ[volume] ⋃ i, A i := ae_le_set.mpr ha.cover
  have hc : ∀ᵐ z ∂volume, ∀ i, z ∈ (D i).region ↔ z ∈ A i :=
    eventually_all.mpr fun i => (D i).cover.mono fun _ h => propext_iff.mp h
  filter_upwards [hu,hc] with z hz he
  intro hi
  obtain ⟨i,h⟩ := mem_iUnion.mp (hz (interior_subset hi))
  exact mem_iUnion.mpr ⟨i,(he i).mpr h⟩

theorem other_color (ha : Admissible A) {i : Fin 4} {j : Fin (D i).color.n} {x : Plane}
    (hi : x ∈ interior square) (hx : x ∈ frontier ((D i).part j)) :
    ∃ (k : Fin 4) (l : Fin (D k).color.n), i ≠ k ∧ x ∈ frontier ((D k).part l) := by
  have h : ∃ k, i ≠ k ∧ x ∈ closure (D k).region := by
    by_contra hn
    let V := interior square ∩ ⋂ k, ⋂ _ : i ≠ k, (closure (D k).region)ᶜ
    have hv : IsOpen V := isOpen_interior.inter (isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => isClosed_closure.isOpen_compl)
    have hxv : x ∈ V := ⟨hi,mem_iInter₂.mpr fun k hk h' => hn ⟨k,hk,h'⟩⟩
    have hs : V ⊆ closure (D i).region := by
      intro z hz
      obtain ⟨k,hk⟩ := mem_iUnion.mp (cover_closure D ha hz.1)
      have he : i = k := by_contra fun h' => mem_iInter₂.mp hz.2 k h' hk
      exact he.symm ▸ hk
    have he := interior_maximal hs hv hxv
    have hreg : interior (closure (D i).region) = (D i).region := (D i).regular
    rw [hreg] at he
    exact (D i).outside_region hx he
  obtain ⟨k,hne,hk⟩ := h
  rw [region,closure_iUnion_of_finite] at hk
  obtain ⟨l,hl⟩ := mem_iUnion.mp hk
  have hd := (colors_disjoint D ha hne).mono ((D i).part_subset j) ((D k).part_subset l)
  exact ⟨k,l,hne,hl,fun h' => disjoint_left.mp (hd.closure_left ((D k).opened l))
    hx.1 (interior_subset h')⟩

end Division
end FourEqualAreas
