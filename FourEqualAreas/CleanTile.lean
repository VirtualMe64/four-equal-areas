import FourEqualAreas.RefillLines
import FourEqualAreas.CornerLabels

/-! A strip refill makes every vertex it touches monochromatic in
a neighborhood. Vertices outside the closed tile keep their old labels. -/
noncomputable section
open MeasureTheory Set Metric
namespace FourEqualAreas.Repair
open Lower

def cleanAt (A : Cells) (z : Plane) : Prop :=
  ∃ (i : Fin 4) (δ : ℝ), 0 < δ ∧ volume ((square ∩ ball z δ) \ A i) = 0

variable {A : Cells} {B : Tile}

namespace Bands
variable (R : Bands B)

theorem ends :
    (∃ i, R.lo i = B.x ∧ R.lo i < R.hi i) ∧
    (∃ j, R.hi j = B.x+B.s ∧ R.lo j < R.hi j) := by
  let F := Finset.univ.filter fun i => 0 < R.m i
  have hn : F.Nonempty := by
    have hp : 0 < ∑ i, R.m i := R.sum.symm ▸ sq_pos_of_pos B.pos
    obtain ⟨i,hi,h⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => R.nonneg i)).mp hp
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩⟩
  have hw (i) (h : i ∈ F) : R.lo i < R.hi i := by
    rw [← sub_pos,R.width]
    exact div_pos (Finset.mem_filter.mp h).2 B.pos
  have hz (j) (h : j ∉ F) : R.m j = 0 := by
    refine le_antisymm (le_of_not_gt fun hj => h ?_) (R.nonneg j)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
  constructor
  · refine ⟨F.min' hn,?_,hw _ (F.min'_mem hn)⟩
    have h : ∑ j ∈ Finset.Iio (F.min' hn), R.m j = 0 :=
      Finset.sum_eq_zero fun j hj => hz j fun hj' =>
        (Finset.mem_Iio.mp hj).not_ge (F.min'_le _ hj')
    rw [lo,h,zero_div,add_zero]
  · refine ⟨F.max' hn,?_,hw _ (F.max'_mem hn)⟩
    have h : ∑ j ∈ Finset.Iic (F.max' hn), R.m j = ∑ j, R.m j :=
      Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hz j fun hj' =>
        hj (Finset.mem_Iic.mpr (F.le_max' _ hj'))
    rw [hi,h,R.sum,sq,mul_div_cancel_right₀ _ B.pos.ne']

private theorem endpoint {a b t u : ℝ} (ht : t = 0 ∨ t = 1)
    (ha : 0 ≤ a) (hb : b ≤ 1) (he : t ∈ Icc a b)
    (hu : u ∈ Icc (0:ℝ) 1) (hd : dist u t < b-a) : u ∈ Icc a b := by
  rw [Real.dist_eq, abs_lt] at hd
  rcases ht with h|h <;> constructor <;>
    linarith only [ha,hb,he.1,he.2,hu.1,hu.2,h,hd.1,hd.2]

theorem cleans (A : Cells) {z : Plane} (hz : ∀ k, z k = 0 ∨ z k = 1)
    (h : z ∈ B.region) : cleanAt (R.fill A) z := by
  have hx : ∃ i, z 0 ∈ Icc (R.lo i) (R.hi i) ∧ R.lo i < R.hi i := by
    rcases hz 0 with h₀|h₀
    · obtain ⟨i,hi,hi'⟩ := R.ends.1
      have he : z 0 = R.lo i := by linarith only [hi,h₀,B.x₀,h.1.1]
      exact ⟨i,he.symm ▸ left_mem_Icc.mpr hi'.le,hi'⟩
    · obtain ⟨i,hi,hi'⟩ := R.ends.2
      have he : z 0 = R.hi i := by linarith only [hi,h₀,B.x₁,h.1.2]
      exact ⟨i,he.symm ▸ right_mem_Icc.mpr hi'.le,hi'⟩
  obtain ⟨i,hi,hw⟩ := hx
  refine ⟨i,min (R.hi i - R.lo i) B.s,lt_min (sub_pos.mpr hw) B.pos,?_⟩
  rw [diff_eq_empty.mpr _,measure_empty]
  rintro w ⟨hs,hd⟩
  have hd' := lt_min_iff.mp (mem_ball.mp hd)
  right
  refine ⟨endpoint (hz 0) (B.x₀.trans (R.left i)) ((R.right i).trans B.x₁) hi (hs 0)
    ((PiLp.dist_apply_le w z 0).trans_lt hd'.1),endpoint (hz 1) B.y₀ B.y₁ h.2 (hs 1) ?_⟩
  rw [add_sub_cancel_left]
  exact (PiLp.dist_apply_le w z 1).trans_lt hd'.2

theorem keeps {z : Plane} (hz : ∀ k, z k = 0 ∨ z k = 1)
    (ha : cleanAt A z) : cleanAt (R.fill A) z := by
  by_cases h : z ∈ B.region
  · exact R.cleans A hz h
  obtain ⟨i,r,hr,hm⟩ := ha
  have ho : IsOpen B.regionᶜ := (rect_closed _ _ _ _).isOpen_compl
  obtain ⟨s,hs,hs'⟩ := isOpen_iff.mp ho z h
  refine ⟨i,min r s,lt_min hr hs,measure_mono_null ?_ hm⟩
  rintro w ⟨⟨hw,hd⟩,hn⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (mem_ball.mp hd)
  exact ⟨⟨hw,mem_ball.mpr h₁⟩,fun h' => hn ((R.outside A i (hs' (mem_ball.mpr h₂))).mpr h')⟩

end Bands

theorem corner_tile (k : Idx) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    ∃ B : Tile, B.s = s ∧ corner k ∈ B.region := by
  let x (j : Fin 2) := (1-s)*corner k j
  have h (j) : 0 ≤ x j ∧ x j+s ≤ 1 ∧ corner k j ∈ Icc (x j) (x j+s) := by
    rcases corner_coordinates k j with e | e <;> simp only [x,e,mem_Icc] <;>
      constructor <;> try constructor <;> try constructor
    all_goals linarith
  exact ⟨⟨x 0,x 1,s,hs,(h 0).1,(h 1).1,(h 0).2.1,(h 1).2.1⟩,rfl,(h 0).2.2,(h 1).2.2⟩

theorem corner_list (z : Plane) (hz : ∀ k, z k = 0 ∨ z k = 1) :
    ∃ k, z = corner k := by
  rcases hz 0 with a|a <;> rcases hz 1 with b|b
  · exact ⟨0,by ext i; fin_cases i; exact a; exact b⟩
  · exact ⟨3,by ext i; fin_cases i; exact a; exact b⟩
  · exact ⟨1,by ext i; fin_cases i; exact a; exact b⟩
  · exact ⟨2,by ext i; fin_cases i; exact a; exact b⟩

end FourEqualAreas.Repair
