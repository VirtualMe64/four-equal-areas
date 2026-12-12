import FourEqualAreas.Strata

/-! At a component boundary point away from intersections, the whole
stratum through the point is a one-sided edge of that component. -/

noncomputable section
open Set MeasureTheory

namespace FourEqualAreas
open Arrangement

namespace Division

variable {E : Set Plane} (D : Division E) {j : Fin D.color.n} {x : Plane} {B : Set Plane}

theorem frontier_meets (hx : x ∈ frontier (D.part j)) (ho : IsOpen B) (hb : x ∈ B) :
    (B ∩ D.part j).Nonempty := mem_closure_iff.mp hx.1 _ ho hb

theorem frontier_not_full (hx : x ∈ frontier (D.part j)) (ho : IsOpen B) (hb : x ∈ B)
    (hc : Convex ℝ B) : ¬ B ⊆ ⋃ k, D.part k := by
  intro h
  have hs := D.preconnected_in_one hc.isPreconnected h j (D.frontier_meets hx ho hb)
  exact hx.2 (interior_maximal hs ho hb)

theorem frontier_not_uniform (hx : x ∈ frontier (D.part j)) (ho : IsOpen B) (hb : x ∈ B)
    (hc : Convex ℝ B) : ¬ uniform B (⋃ k, D.part k) := by
  rintro (h|h)
  · exact D.frontier_not_full hx ho hb hc h
  · obtain ⟨y,hy,hy'⟩ := D.frontier_meets hx ho hb
    exact disjoint_left.mp h hy (mem_iUnion.mpr ⟨j,hy'⟩)

theorem frontier_side {M : Line} (hx : x ∈ frontier (D.part j)) (ho : IsOpen B) (hb : x ∈ B)
    (hc : Convex ℝ B) (hp : M.proper)
    (hl : uniform (B ∩ below M) (⋃ k, D.part k)) (hh : uniform (B ∩ above M) (⋃ k, D.part k)) :
    B ∩ D.part j = B ∩ below M ∨ B ∩ D.part j = B ∩ above M := by
  have hu := isOpen_iUnion D.opened
  have hv := local_convex hp hu D.regular ho hc hl hh
  obtain ⟨y,hy,hy'⟩ := D.frontier_meets hx ho hb
  have hyu : y ∈ B ∩ ⋃ k, D.part k := ⟨hy,mem_iUnion.mpr ⟨j,hy'⟩⟩
  have he : B ∩ D.part j = B ∩ ⋃ k, D.part k := by
    refine Subset.antisymm (inter_subset_inter_right _ (subset_iUnion _ j)) ?_
    exact subset_inter inter_subset_left (D.preconnected_in_one hv.isPreconnected
      inter_subset_right j ⟨y,hyu,hy'⟩)
  rw [he]
  rcases local_shape hp hu D.regular ho hl hh with h | h | h | h
  · exact False.elim (D.frontier_not_full hx ho hb hc (h ▸ inter_subset_right))
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (notMem_empty y (h ▸ hyu))

end Division

namespace Arrangement

def Line.reverse (M : Line) : Line := ⟨-M.a,-M.b,-M.d⟩

theorem reverse_level (M : Line) : M.reverse.level = M.level := by
  ext z
  simp only [Line.reverse,Line.level,mem_setOf_eq,Line.form,neg_mul,← neg_add,neg_inj]

theorem reverse_below (M : Line) : below M.reverse = above M := by
  ext z
  simp only [Line.reverse,below,above,mem_setOf_eq,Line.form,neg_mul,← neg_add,neg_lt_neg_iff]

theorem slice_either {M : Line} {U E : Set Plane} (hp : M.proper) (ho : IsOpen U)
    (hc : Convex ℝ U) (hi : U ⊆ interior square) (hn : (U ∩ M.level).Nonempty)
    (h : U ∩ E = U ∩ below M ∨ U ∩ E = U ∩ above M) :
    ∃ L : StraightEdge, L.segment = U ∩ M.level ∧ L.Bounds E := by
  rcases h with h | h
  · exact line_slice hp ho hc hi hn h
  · have hp' : M.reverse.proper := by simpa [Line.reverse, Line.proper] using hp
    rw [← reverse_level M] at hn ⊢
    rw [← reverse_below M] at h
    exact line_slice hp' ho hc hi hn h

variable {n : ℕ} {L : Fin n → Line} {label : (Fin n → Prop) → Fin 4} {i : Fin 4}
  {E : Set Plane} (D : Division E) {j : Fin D.color.n} {x : Plane}

theorem active_line (he : E =ᵐ[volume] {z | z ∈ square ∧ label (pattern L z) = i})
    (hx : x ∈ frontier (D.part j)) (hi : x ∈ interior square) :
    ∃ k, (L k).proper ∧ (L k).side x = 0 := by
  by_contra hn
  apply D.frontier_not_uniform hx (band_open L x) (band_mem L hi) (band_convex L x)
  apply uniform_of_ae (band_open L x) (isOpen_iUnion D.opened) D.regular (D.cover.trans he)
  intro y hy z hz
  have h : pattern L y = pattern L z := by
    funext k
    by_cases ha : (L k).side x = 0
    · have hp : ¬(L k).proper := fun h' => hn ⟨k,h',ha⟩
      simp only [Line.proper,not_or,ne_eq,not_not] at hp
      simp [pattern,Line.side,Line.form,hp.1,hp.2]
    · exact propext ((band_fixed hy k ha).trans (band_fixed hz k ha).symm)
  simp only [mem_setOf,h,interior_subset hy.1,interior_subset hz.1]

theorem boundary_stratum (he : E =ᵐ[volume] {z | z ∈ square ∧ label (pattern L z) = i})
    (hx : x ∈ frontier (D.part j)) (hi : x ∈ interior square) (hv : x ∉ vertices L) :
    ∃ S : StraightEdge, S.segment = stratum L (signs L x) ∧ S.Bounds (D.part j) := by
  obtain ⟨k,hp,ha⟩ := active_line D he hx hi
  have hm (l) (hl : (L l).side x = 0) : ∃ r, ∀ z, (L l).side z = r*(L k).side z := by
    refine Line.proportional hp ha hl ?_
    by_contra hn
    exact hv (mem_iUnion₂.mpr ⟨k,l,ha,hl,hn⟩)
  rw [stratum_eq hv hp ha]
  apply slice_either hp (band_open L x) (band_convex L x) inter_subset_left
    ⟨x,band_mem L hi,sub_eq_zero.mp ha⟩
  apply D.frontier_side hx (band_open L x) (band_mem L hi) (band_convex L x) hp
  · apply uniform_of_ae ((band_open L x).inter (isOpen_lt (L k).continuous continuous_const))
      (isOpen_iUnion D.opened) D.regular (D.cover.trans he)
    rintro y ⟨hy,h₁⟩ z ⟨hz,h₂⟩
    have h := agree hm (band_fixed hy) (band_fixed hz) (Or.inl ⟨sub_neg.mpr h₁,sub_neg.mpr h₂⟩)
    simp only [mem_setOf,h,interior_subset hy.1,interior_subset hz.1]
  · apply uniform_of_ae ((band_open L x).inter (isOpen_lt continuous_const (L k).continuous))
      (isOpen_iUnion D.opened) D.regular (D.cover.trans he)
    rintro y ⟨hy,h₁⟩ z ⟨hz,h₂⟩
    have h := agree hm (band_fixed hy) (band_fixed hz) (Or.inr ⟨sub_pos.mpr h₁,sub_pos.mpr h₂⟩)
    simp only [mem_setOf,h,interior_subset hy.1,interior_subset hz.1]

end Arrangement
end FourEqualAreas
