import FourEqualAreas.Multiplicity

/-! A slicing certificate for the isoperimetric bound. Each edge is used
once even if the region has holes or a slice has many components. -/
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace FourEqualAreas
open Corner

theorem StraightEdge.between (L : StraightEdge) {x : Plane} (hx : x ∈ L.segment) (i : Fin 2) :
    x i ∈ uIcc (L.src i) (L.dst i) := by
  obtain ⟨t,ht,he⟩ := L.param hx
  rw [he i,mem_uIcc]
  unfold line
  rcases le_total (L.src i) (L.dst i) with h|h
  · left; constructor <;> nlinarith [ht.1,ht.2]
  · right; constructor <;> nlinarith [ht.1,ht.2]

def tall (b k t : ℝ) := G (k * |t-b|)

private theorem tall_between {b k s t x : ℝ} (hk : 0 < k)
    (hb : (b ≤ s ∧ b ≤ t) ∨ (s ≤ b ∧ t ≤ b)) (hx : x ∈ uIcc s t) :
    tall b k x ∈ uIcc (tall b k s) (tall b k t) := by
  have hm : Monotone (fun z => G (k*z)) :=
    fun _ _ h => G_mono (mul_le_mul_of_nonneg_left h hk.le)
  refine hm.mapsTo_uIcc (show |x-b| ∈ uIcc |s-b| |t-b| from ?_)
  rcases hb with ⟨hs,ht⟩|⟨hs,ht⟩
  · have he := le_trans (le_min hs ht) hx.1
    rw [abs_of_nonneg (sub_nonneg.mpr hs),abs_of_nonneg (sub_nonneg.mpr ht),
      abs_of_nonneg (sub_nonneg.mpr he)]
    exact (show Monotone (fun r : ℝ => r-b) from fun _ _ h => sub_le_sub_right h b).mapsTo_uIcc hx
  · have he := le_trans hx.2 (max_le hs ht)
    rw [abs_of_nonpos (sub_nonpos.mpr hs),abs_of_nonpos (sub_nonpos.mpr ht),
      abs_of_nonpos (sub_nonpos.mpr he)]
    exact (show Antitone (fun r : ℝ => -(r-b)) from fun _ _ h => neg_le_neg (sub_le_sub_right h b)).mapsTo_uIcc hx

variable {ι : Type} {I : Finset ι} {L : ι → StraightEdge} {i j : Fin 2}
  {b d m a : ℝ} {E : Set ℝ}

/-- The extremes lie on one side of the baseline. The cost is the sum
of the lengths of all listed edges. -/
theorem shadow_bound (hij : i ≠ j) (hbd : b ≠ d) (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hend : ∀ e ∈ I, (L e).src j ∈ uIcc b d ∧ (L e).dst j ∈ uIcc b d)
    (he : E.Finite)
    (hc : ∀ t ∈ uIcc b d, t ∉ E → Covered I m (fun e => t ∈ uIcc ((L e).src j) ((L e).dst j)))
    (hs : a ≤ ∑ e ∈ I, (L e).amount i j b) :
    √(m*π*a) ≤ ∑ e ∈ I, (L e).len := by
  let k := radius / |d-b|
  have hp := abs_pos.mpr (sub_ne_zero.mpr hbd.symm)
  have hk : 0 < k := div_pos radius_pos hp
  have hd : k * |d-b| = radius := div_mul_cancel₀ _ hp.ne'
  have hb {t : ℝ} (ht : t ∈ uIcc b d) : k * |t-b| ≤ radius := by
    refine (mul_le_mul_of_nonneg_left ?_ hk.le).trans hd.le
    rcases mem_uIcc.mp ht with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
      exact (sub_le_sub_right h.2 b).trans (le_abs_self _)
    · rw [abs_of_nonpos (sub_nonpos.mpr h.2)]
      exact (neg_le_neg (sub_le_sub_right h.1 b)).trans (neg_le_abs _)
  have ht : Continuous (tall b k) := G_cont.comp (by fun_prop)
  have h₀ : tall b k b = 0 := by simp [tall,G]
  have h₁ : tall b k d = radius^2 * π / 4 := by rw [tall,hd,G_radius]
  have hv : m * (radius^2 * π / 4) ≤ ∑ e ∈ I, (L e).swing j b k := by
    have hv := multiplicity I (fun e => tall b k ((L e).src j)) (fun e => tall b k ((L e).dst j))
      (l := 0) (r := radius^2 * π / 4) hm (he.image (tall b k))
    rw [sub_zero] at hv
    apply hv
    intro u hu he'
    have hu' : u ∈ uIcc (tall b k b) (tall b k d) := by
      rw [h₀,h₁]; exact Icc_subset_uIcc hu
    obtain ⟨t,ht',rfl⟩ := intermediate_value_uIcc ht.continuousOn hu'
    apply (hc t ht' (fun h => he' ⟨t,h,rfl⟩)).mono
    intro e h h'
    apply tall_between hk _ h'
    obtain ⟨h₁,h₂⟩ := hend e h
    rcases le_total b d with he|he
    · rw [uIcc_of_le he] at h₁ h₂
      exact Or.inl ⟨h₁.1,h₂.1⟩
    · rw [uIcc_of_ge he] at h₁ h₂
      exact Or.inr ⟨h₁.2,h₂.2⟩
  have ht' : m * (radius^2 * π / 4) + k^2 * a ≤ radius*k*∑ e ∈ I, (L e).len := by
    refine (add_le_add hv (mul_le_mul_of_nonneg_left hs (sq_nonneg k))).trans ?_
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun e h =>
      (L e).budget hij hk (hb (hend e h).1) (hb (hend e h).2)
  apply le_of_mul_le_mul_left _ (mul_pos radius_pos hk)
  refine le_trans ?_ ht'
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  nlinarith only [sq_nonneg (m * (radius^2 * π / 4) - k^2 * a)]

end FourEqualAreas
