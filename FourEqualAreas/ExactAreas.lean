import FourEqualAreas.Transfer

/-! Correct all four areas with at most three local replacements.
No corner condition or uniform bound on the number of faces is needed. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace FourEqualAreas.Repair

variable {A : Cells} {G : Grid}

theorem Tiling.two_bad (h : Tiling A) (hn : (bad A).Nonempty) :
    2 ≤ (bad A).card := by
  obtain ⟨i,j,hi,hj⟩ := h.imbalance hn
  have hn : i ≠ j := by rintro rfl; exact hi.not_ge hj.le
  have hs : ({i,j} : Finset (Fin 4)) ⊆ bad A := by
    rw [Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_bad,mem_bad]
    exact ⟨hi.ne',hj.ne⟩
  simpa [hn] using Finset.card_le_card hs

theorem Tiling.correct (h : Tiling A) (hp : polygonal A) (hc : Close A G)
    {K : ℝ} (hk : 0 < K)
    (hcost : ∀ {B : Tile} (R : Bands B) {Q : Cells}, Tiling Q →
      total (R.fill Q) ≤ total Q + ENNReal.ofReal (K*B.s))
    (n : ℕ) (hn : (bad A).card ≤ n+1) :
    ∃ P, Admissible P ∧ polygonal P ∧ total P ≤ total A + ENNReal.ofReal (n*(K*G.s)) := by
  have hs := mul_pos hk G.pos
  induction n generalizing A with
  | zero =>
    have he (i) : volume.real (A i) = 1/4 := by
      by_contra ht
      have h' := h.two_bad ⟨i,mem_bad.mpr ht⟩
      omega
    exact ⟨A,h.admissible he,hp,le_self_add⟩
  | succ n ih =>
    by_cases he : ∀ i, volume.real (A i) = 1/4
    · exact ⟨A,h.admissible he,hp,le_self_add⟩
    push Not at he
    obtain ⟨i,hi⟩ := he
    obtain ⟨B,R,hB,ht,hp',hc',hl⟩ := h.progress hp hc ⟨i,mem_bad.mpr hi⟩
    obtain ⟨P,hP,hP',hle⟩ := ih ht hp' hc' (by omega)
    refine ⟨P,hP,hP',hle.trans ((add_le_add (hcost R h) le_rfl).trans ?_)⟩
    rw [hB,add_assoc,← ENNReal.ofReal_add hs.le (mul_nonneg (Nat.cast_nonneg _) hs.le),
      Nat.cast_succ,add_mul,one_mul,add_comm (K*G.s)]

/-- Uniform area tolerance depending only on the desired perimeter error. -/
theorem exact_areas (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {A : Cells}, Tiling A → polygonal A →
      (∀ i, |volume.real (A i) - 1/4| ≤ δ) →
      ∃ P, Admissible P ∧ polygonal P ∧ total P ≤ total A + ENNReal.ofReal ε := by
  obtain ⟨K,hk,hcost⟩ := Bands.cost
  obtain ⟨G,hG⟩ := Grid.exists_small (div_pos hε (show 0 < 3*K by positivity))
  refine ⟨G.s^2/4,div_pos (sq_pos_of_pos G.pos) (by norm_num),?_⟩
  intro A ha hp hc
  have hn : (bad A).card ≤ 3+1 := by
    simpa using (Finset.card_le_univ (bad A))
  obtain ⟨P,hP,hP',ht⟩ := ha.correct hp (G := G) hc hk hcost 3 hn
  refine ⟨P,hP,hP',ht.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))⟩
  rw [Nat.cast_ofNat,← mul_assoc,mul_comm]
  exact (le_div_iff₀ (by positivity)).mp hG

end FourEqualAreas.Repair
