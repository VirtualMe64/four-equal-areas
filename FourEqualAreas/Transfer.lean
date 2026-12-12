import FourEqualAreas.DonorTile
import FourEqualAreas.AllPolygons

/-! Transfer area from an oversized cell to an undersized cell by
refilling a single grid tile. At least one area becomes exact. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace FourEqualAreas.Repair

variable {A : Cells} {B : Tile} {i j : Fin 4} {δ : ℝ}

def Bands.move (R : Bands B) (i j : Fin 4) (δ : ℝ) (hδ : 0 ≤ δ) (hm : δ ≤ R.m i) :
    Bands B where
  m k := R.m k + (if k = j then δ else 0) - (if k = i then δ else 0)
  nonneg k := by
    have h : (if k = i then δ else 0) ≤ R.m k := by
      split
      · subst k; exact hm
      · exact R.nonneg k
    exact sub_nonneg.mpr (h.trans (le_add_of_nonneg_right (ite_nonneg hδ le_rfl)))
  sum := by
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,R.sum]
    simp

theorem Tiling.move (h : Tiling A) (hp : polygonal A) (B : Tile) (i j : Fin 4)
    (hδ : 0 ≤ δ) (hm : δ ≤ volume.real (A i ∩ B.region)) :
    ∃ R : Bands B, Tiling (R.fill A) ∧ polygonal (R.fill A) ∧
      ∀ k, volume.real (R.fill A k) =
        volume.real (A k) + (if k = j then δ else 0) - (if k = i then δ else 0) := by
  let R := (original h B).move i j δ hδ hm
  refine ⟨R,R.tiling h,R.polygon h hp,fun k => ?_⟩
  rw [R.area h]
  simp only [R,Bands.move]
  ring

def bad (A : Cells) := Finset.univ.filter fun i => volume.real (A i) ≠ 1/4

@[simp] theorem mem_bad {i : Fin 4} : i ∈ bad A ↔ volume.real (A i) ≠ 1/4 := by
  simp [bad]

theorem Tiling.imbalance (h : Tiling A) (hn : (bad A).Nonempty) :
    ∃ i j, 1/4 < volume.real (A i) ∧ volume.real (A j) < 1/4 := by
  obtain ⟨k,hk⟩ := hn
  have hk' := mem_bad.mp hk
  have he : ∑ _ : Fin 4, (1/4 : ℝ) = 1 := by norm_num
  have hi : ∃ i, 1/4 < volume.real (A i) := by
    by_contra! ht
    have hh := Finset.sum_lt_sum (fun i _ => ht i)
      ⟨k,Finset.mem_univ k,(ht k).lt_of_ne hk'⟩
    rw [h.mass,he] at hh
    exact hh.false
  obtain ⟨i,hi⟩ := hi
  have hj : ∃ j, volume.real (A j) < 1/4 := by
    by_contra! ht
    have hh := Finset.sum_lt_sum (fun j _ => ht j) ⟨i,Finset.mem_univ i,hi⟩
    rw [h.mass,he] at hh
    exact hh.false
  obtain ⟨j,hj⟩ := hj
  exact ⟨i,j,hi,hj⟩

def Close (A : Cells) (G : Grid) := ∀ i, |volume.real (A i) - 1/4| ≤ G.s^2/4

theorem transfer_progress {P : Cells} {G : Grid} (h : Close A G)
    (hi : 1/4 < volume.real (A i)) (hj : volume.real (A j) < 1/4)
    (hd : δ = min (volume.real (A i) - 1/4) (1/4 - volume.real (A j)))
    (hp : ∀ k, volume.real (P k) =
      volume.real (A k) + (if k = j then δ else 0) - (if k = i then δ else 0)) :
    Close P G ∧ (bad P).card < (bad A).card := by
  have hn : i ≠ j := by rintro rfl; exact hi.not_ge hj.le
  have ei : volume.real (P i) = volume.real (A i) - δ := by simp [hp,hn]
  have ej : volume.real (P j) = volume.real (A j) + δ := by simp [hp,hn.symm]
  have hδ : 0 < δ := hd.symm ▸ lt_min (sub_pos.mpr hi) (sub_pos.mpr hj)
  have di : δ ≤ volume.real (A i) - 1/4 := hd.trans_le (min_le_left _ _)
  have dj : δ ≤ 1/4 - volume.real (A j) := hd.trans_le (min_le_right _ _)
  constructor
  · intro k
    have hk := abs_le.mp (h k)
    by_cases hki : k = i
    · subst k
      rw [ei,abs_le]
      constructor <;> linarith
    by_cases hkj : k = j
    · subst k
      rw [ej,abs_le]
      constructor <;> linarith
    simpa only [hp,if_neg hki,if_neg hkj,add_zero,sub_zero] using h k
  · have hs : bad P ⊆ bad A := by
      intro k hk
      rw [mem_bad] at hk ⊢
      by_cases hki : k = i
      · exact hki.symm ▸ hi.ne'
      by_cases hkj : k = j
      · exact hkj.symm ▸ hj.ne
      simpa [hp,hki,hkj] using hk
    apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset hs).mpr
    rcases le_total (volume.real (A i)-1/4) (1/4-volume.real (A j)) with hle|hle
    · rw [min_eq_left hle] at hd
      refine ⟨i,mem_bad.mpr hi.ne',?_⟩
      rw [mem_bad,not_not,ei]; linarith
    · rw [min_eq_right hle] at hd
      refine ⟨j,mem_bad.mpr hj.ne,?_⟩
      rw [mem_bad,not_not,ej]; linarith

theorem Tiling.progress (h : Tiling A) (hp : polygonal A) {G : Grid} (hc : Close A G)
    (hn : (bad A).Nonempty) :
    ∃ (B : Tile) (R : Bands B), B.s = G.s ∧ Tiling (R.fill A) ∧ polygonal (R.fill A) ∧
      Close (R.fill A) G ∧ (bad (R.fill A)).card < (bad A).card := by
  obtain ⟨i,j,hi,hj⟩ := h.imbalance hn
  obtain ⟨B,hs,hm⟩ := G.donor (h.contained i) hi
  let δ := min (volume.real (A i) - 1/4) (1/4 - volume.real (A j))
  have hd : 0 < δ := lt_min (sub_pos.mpr hi) (sub_pos.mpr hj)
  have he : δ ≤ volume.real (A i ∩ B.region) :=
    (min_le_left _ _).trans ((abs_le.mp (hc i)).2.trans hm.le)
  obtain ⟨R,ht,hp',he'⟩ := h.move hp B i j hd.le he
  exact ⟨B,R,hs,ht,hp',transfer_progress hc hi hj rfl he'⟩

end FourEqualAreas.Repair
