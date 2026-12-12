import FourEqualAreas.GridLimit

/-! The Poincaré–Miranda theorem for two continuous functions on the square,
allowing non-strict boundary signs and simultaneous zeros on the boundary. -/

noncomputable section
open Set Metric Real

namespace FourEqualAreas.Grid

theorem miranda {F G : ℝ × ℝ → ℝ} (hf : ContinuousOn F box) (hg : ContinuousOn G box)
    (hF : ∀ t ∈ Icc (0:ℝ) 1, F (0,t) ≤ 0 ∧ 0 ≤ F (1,t))
    (hG : ∀ t ∈ Icc (0:ℝ) 1, G (t,0) ≤ 0 ∧ 0 ≤ G (t,1)) :
    ∃ z ∈ box, F z = 0 ∧ G z = 0 := by
  have hne : box.Nonempty := ⟨(0,0),⟨le_rfl,zero_le_one⟩,le_rfl,zero_le_one⟩
  obtain ⟨z,hz,hm⟩ := compact.exists_isMinOn hne (hf.abs.add hg.abs)
  by_cases he : F z = 0 ∧ G z = 0
  · exact ⟨z,hz,he⟩
  let ε := (|F z| + |G z|)/2
  have hp : 0 < ε := by
    apply half_pos
    by_cases h : F z = 0
    · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr fun h' => he ⟨h,h'⟩)
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr h) (abs_nonneg _)
  obtain ⟨n,hn,fn,gn⟩ := uniform_mesh hf hg hp
  let A : Label := fun i j => mark (F (node n i j)) (i = n)
  let B : Label := fun i j => mark (G (node n i j)) (j = n)
  have hzero : (0 : ℕ) ≠ n := hn.ne
  have hpos : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have left (x : ℝ) (hx : x ≤ 0) : mark x (0 = n) = 0 := by
    simp [mark,hzero,hx.not_gt]
  have right (x : ℝ) (hx : 0 ≤ x) : mark x True = 1 := by
    simp only [mark, and_true, if_pos (hx.eq_or_lt.elim (fun h => Or.inr h.symm) Or.inl)]
  have ha (j : ℕ) (hj : j ≤ n) : A 0 j = 0 ∧ A n j = 1 := by
    simp only [A, node, Nat.cast_zero, zero_div, div_self hpos]
    exact ⟨left _ (hF _ (sample_mem hn hj)).1, right _ (hF _ (sample_mem hn hj)).2⟩
  have hb (i : ℕ) (hi : i ≤ n) : B i 0 = 0 ∧ B i n = 1 := by
    simp only [B, node, Nat.cast_zero, zero_div, div_self hpos]
    exact ⟨left _ (hG _ (sample_mem hn hi)).1, right _ (hG _ (sample_mem hn hi)).2⟩
  obtain ⟨i,hi,j,hj,h₁,h₂⟩ := nonflat ha hb
  have hf' : |F (node n i j)| < ε := lt_of_not_ge fun h =>
    h₁ (near_corners hn hi hj fn (fun r _ => ⟨r=n,inferInstance,rfl⟩) h)
  have hg' : |G (node n i j)| < ε := lt_of_not_ge fun h =>
    h₂ (near_corners hn hi hj gn (fun _ s => ⟨s=n,inferInstance,rfl⟩) h)
  have hmin : |F z| + |G z| ≤ |F (node n i j)| + |G (node n i j)| :=
    hm (node_mem hn hi.le hj.le)
  unfold ε at hf' hg'
  linarith only [hf',hg',hmin]

end FourEqualAreas.Grid
