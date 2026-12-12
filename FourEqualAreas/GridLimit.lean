import FourEqualAreas.GridIndex
import Mathlib.Tactic.Positivity

/-! Weak signs on opposite faces suffice. A zero is given the sign forced by
its face. A sufficiently fine mesh turns a non-flat cell into an approximate
common zero. -/

noncomputable section
open Set Real Metric

namespace FourEqualAreas.Grid

def box : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
theorem compact : IsCompact box := isCompact_Icc.prod isCompact_Icc

def mark (x : ℝ) (last : Prop) [Decidable last] : ℤ :=
  if 0 < x ∨ x = 0 ∧ last then 1 else 0

theorem mark_stable {x y ε : ℝ} (hx : ε ≤ |x|) (h : dist x y < ε)
    (p q : Prop) [Decidable p] [Decidable q] : mark y q = mark x p := by
  rw [Real.dist_eq, abs_lt] at h
  rcases le_total 0 x with hp | hn
  · rw [abs_of_nonneg hp] at hx
    have hx' : 0 < x := by linarith only [hx,h.1,h.2]
    have hy' : 0 < y := by linarith only [hx,h.2]
    simp [mark,hx',hy']
  · rw [abs_of_nonpos hn] at hx
    have hx' : x < 0 := by linarith only [hx,h.1,h.2]
    have hy' : y < 0 := by linarith only [hx,h.1]
    simp [mark,hx'.not_gt,hx'.ne,hy'.not_gt,hy'.ne]

def node (n i j : ℕ) : ℝ × ℝ := (i / (n:ℝ), j / (n:ℝ))

theorem sample_mem {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i ≤ n) :
    (i:ℝ) / n ∈ Icc (0:ℝ) 1 := by
  refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr ?_⟩
  rw [one_mul]
  exact Nat.cast_le.mpr hi

theorem node_mem {n i j : ℕ} (hn : 0 < n) (hi : i ≤ n) (hj : j ≤ n) :
    node n i j ∈ box := ⟨sample_mem hn hi, sample_mem hn hj⟩

theorem adjacent {n : ℕ} (hn : 0 < n) (i : ℕ) :
    dist ((i:ℝ)/n) (((i+1:ℕ):ℝ)/n) = 1/(n:ℝ) := by
  rw [Real.dist_eq, ← sub_div, Nat.cast_add, Nat.cast_one, sub_add_cancel_left,
    neg_div, abs_neg, abs_of_nonneg (by positivity)]

def fine (n : ℕ) (F : ℝ × ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ x ∈ box, ∀ y ∈ box, dist x y ≤ 1/(n:ℝ) → dist (F x) (F y) < ε

theorem near_corners {n i j : ℕ} (hn : 0 < n) (hi : i < n) (hj : j < n)
    {F : ℝ × ℝ → ℝ} {ε : ℝ} (hf : fine n F ε) {A : Label}
    (ha : ∀ r s, ∃ p : Prop, ∃ d : Decidable p, A r s = @mark (F (node n r s)) p d)
    (hx : ε ≤ |F (node n i j)|) : flat A i j := by
  have he (r s : ℕ) (hr : r ≤ n) (hs : s ≤ n)
      (hd : dist (node n i j) (node n r s) ≤ 1/(n:ℝ)) : A r s = A i j := by
    obtain ⟨p,hp,ep⟩ := ha r s
    obtain ⟨q,hq,eq⟩ := ha i j
    rw [ep,eq]
    exact @mark_stable _ _ ε hx
      (hf _ (node_mem hn hi.le hj.le) _ (node_mem hn hr hs) hd) q p hq hp
  refine ⟨he _ _ hi hj.le ?_, he _ _ hi.le hj ?_, he _ _ hi hj ?_⟩ <;>
    simp only [node, Prod.dist_eq, adjacent hn, dist_self, max_le_iff] <;>
    constructor <;> first | exact le_rfl | positivity

theorem uniform_mesh {F G : ℝ × ℝ → ℝ} (hf : ContinuousOn F box) (hg : ContinuousOn G box)
    {ε : ℝ} (he : 0 < ε) : ∃ n : ℕ, 0 < n ∧ fine n F ε ∧ fine n G ε := by
  obtain ⟨a,ha,fa⟩ := uniformContinuousOn_iff.mp (compact.uniformContinuousOn_of_continuous hf) ε he
  obtain ⟨b,hb,gb⟩ := uniformContinuousOn_iff.mp (compact.uniformContinuousOn_of_continuous hg) ε he
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (lt_min ha hb)
  rw [← Nat.cast_add_one] at hm
  exact ⟨m+1, Nat.succ_pos _, fun _ hx _ hy h => fa _ hx _ hy (h.trans_lt (lt_min_iff.mp hm).1),
    fun _ hx _ hy h => gb _ hx _ hy (h.trans_lt (lt_min_iff.mp hm).2)⟩

end FourEqualAreas.Grid
