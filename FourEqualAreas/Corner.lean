import FourEqualAreas.CornerEdge

/-! A sharp corner inequality for polygonal chains, with no convexity or
simplicity assumption. Each chain starts on an axis and ends at the chosen
point of greatest diagonal reach. The second chain uses swapped coordinates. -/

noncomputable section
open Real Set MeasureTheory

namespace FourEqualAreas.Corner

structure Chain where
  n : ℕ
  vertex : ℕ → Point

namespace Chain

def finish (P : Chain) := P.vertex P.n
def len (P : Chain) := ∑ i ∈ Finset.range P.n, length (P.vertex i) (P.vertex (i+1))
def area (P : Chain) := ∑ i ∈ Finset.range P.n, signed (P.vertex i) (P.vertex (i+1))

/-- Every vertex lies in the nonnegative quadrant below the given diagonal. -/
def inside (P : Chain) (s : ℝ) : Prop :=
  ∀ i, i ≤ P.n → 0 ≤ (P.vertex i).1 ∧ 0 ≤ (P.vertex i).2 ∧
    (P.vertex i).1 + (P.vertex i).2 ≤ s

theorem bound (P : Chain) {k s : ℝ} (hk : 0 < k) (hs : k*s = 2*tip)
    (h0 : (P.vertex 0).2 = 0) (hi : P.inside s) :
    potential k P.finish + k^2 * P.area ≤ radius * k * P.len := by
  have hv (i : ℕ) (h : i ≤ P.n) : k*(P.vertex i).2 ∈ Icc 0 (2*tip) := by
    obtain ⟨hx, hy, he⟩ := hi i h
    exact ⟨mul_nonneg hk.le hy, hs ▸ mul_le_mul_of_nonneg_left (by linarith only [hx,he]) hk.le⟩
  have hz : potential k (P.vertex 0) = 0 := by simp [potential, h0, G]
  have ht := Finset.sum_range_sub (fun i => potential k (P.vertex i)) P.n
  rw [hz, sub_zero] at ht
  rw [finish, ← ht, area, len, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i h
  have hl := Finset.mem_range.mp h
  exact edge_bound hk (hv i hl.le) (hv (i+1) hl)

end Chain

/-- Algebraic form of a polygonal corner. The total signed area is the
shoelace sum of the two chains, with the upper chain reversed and reflected. -/
structure Pair (P Q : Chain) : Prop where
  start₁ : (P.vertex 0).2 = 0
  start₂ : (Q.vertex 0).2 = 0
  meet : Q.finish = P.finish.swap
  positive : 0 < P.finish.1 + P.finish.2
  first : P.inside (P.finish.1 + P.finish.2)
  second : Q.inside (P.finish.1 + P.finish.2)

def reach (P : Chain) : ℝ := c * (P.finish.1 + P.finish.2)

theorem scaled_bound {P Q : Chain} (h : Pair P Q) {k : ℝ} (hk : 0 < k)
    (hs : k*(P.finish.1 + P.finish.2) = 2*tip) :
    1/4 + k^2 * (P.area + Q.area) ≤ radius*k*(P.len + Q.len - reach P) := by
  have h₁ := P.bound hk hs h.start₁ h.first
  have h₂ := Q.bound hk hs h.start₂ h.second
  have hz := h.first P.n le_rfl
  have hx : 0 ≤ k*P.finish.1 := mul_nonneg hk.le hz.1
  have hy : 0 ≤ k*P.finish.2 := mul_nonneg hk.le hz.2.1
  have ht := tip_minimum hx hy (by rw [← mul_add, hs])
  rw [h.meet] at h₂
  simp only [potential, Prod.fst_swap, Prod.snd_swap] at h₁ h₂
  unfold offset at ht
  unfold reach
  linarith only [ht, h₁, h₂]

theorem rescale {a k L : ℝ} (ha : 0 ≤ a) (hk : 0 < k)
    (h : 1/4 + k^2 * a ≤ radius*k*L) :
    2 * √(v*a) ≤ L := by
  have hq : k * √a ≤ 1/4 + k^2 * a := by
    have e := sq_nonneg (k * √a - 1/2)
    nlinarith only [e, congrArg (fun x => k^2 * x) (Real.sq_sqrt ha)]
  apply le_of_mul_le_mul_left _ (mul_pos radius_pos hk)
  rw [Real.sqrt_mul v_pos.le]
  have he : radius * (2 * √v) = 1 := by
    rw [radius, one_div, inv_mul_cancel₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr v_pos)).ne']
  calc
    _ = radius * (2 * √v) * (k * √a) := by ring
    _ ≤ _ := by rw [he, one_mul]; exact hq.trans h

/-- Sharp lower bound for two arbitrary finite chains. An area lower bound
suffices, so the same inequality applies when the enclosed region has holes. -/
theorem corner_inequality {P Q : Chain} (h : Pair P Q) {a : ℝ}
    (ha : 0 ≤ a) (harea : a ≤ P.area + Q.area) :
    2 * √(v*a) ≤ P.len + Q.len - reach P := by
  let k := 2*tip / (P.finish.1 + P.finish.2)
  have hk : 0 < k := div_pos (mul_pos (by norm_num) tip_pos) h.positive
  have hs : k * (P.finish.1 + P.finish.2) = 2*tip := div_mul_cancel₀ _ h.positive.ne'
  exact rescale ha hk ((add_le_add_left (mul_le_mul_of_nonneg_left harea (sq_nonneg k)) _).trans
    (scaled_bound h hk hs))

end FourEqualAreas.Corner
