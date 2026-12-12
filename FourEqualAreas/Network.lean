import FourEqualAreas.Accounting

/-! The weighted adjacency graph of the four connected cells. A zero entry
means that no edge of positive length is shared. -/

noncomputable section
open Finset Real

namespace FourEqualAreas.Lower

abbrev Idx := Fin 4

structure Network where
  link : Idx → Idx → ℝ
  symm : ∀ i j, link i j = link j i
  zero : ∀ i, link i i = 0
  nonneg : ∀ i j, 0 ≤ link i j

namespace Network

def p (N : Network) (i : Idx) := ∑ j, N.link i j

/-- Length separating this pair from its complement. -/
def cut (N : Network) (i j : Idx) := N.p i + N.p j - 2*N.link i j

/-- Double-counted length between the remaining two cells. -/
def remaining (N : Network) (i j : Idx) :=
  ∑ k ∈ (univ.erase i).erase j, ∑ l ∈ (univ.erase i).erase j, N.link k l

theorem accounting (N : Network) {i j : Idx} (hne : i ≠ j) (h : N.link i j = 0) :
    (∑ k, N.p k) = 2*(N.p i + N.p j) + N.remaining i j := by
  have hj := mem_erase_of_ne_of_mem hne.symm (mem_univ j)
  have row (k : Idx) : (∑ l ∈ (univ.erase i).erase j, N.link k l) =
      N.p k - N.link i k - N.link j k := by
    rw [sum_erase_eq_sub hj, sum_erase_eq_sub (mem_univ i), p, N.symm i k, N.symm j k]
  unfold remaining
  simp_rw [row]
  rw [sum_sub_distrib, sum_sub_distrib]
  simp only [sum_erase_eq_sub hj, sum_erase_eq_sub (mem_univ i), N.zero, N.symm j i, h]
  unfold p
  ring

/-- Deleting i separates the other cells into two nonempty groups. -/
def separates (N : Network) (i : Idx) : Prop :=
  ∃ S T : Finset Idx, S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧ S ∪ T = univ.erase i ∧
    ∀ j ∈ S, ∀ k ∈ T, N.link j k = 0

theorem singleton_side (N : Network) {i : Idx} {S T : Finset Idx} (hc : S.card = 1)
    (hu : S ∪ T = univ.erase i) (hz : ∀ j ∈ S, ∀ k ∈ T, N.link j k = 0) :
    ∃ j, i ≠ j ∧ N.p j = N.link i j := by
  obtain ⟨j, rfl⟩ := card_eq_one.mp hc
  have hj : j ∈ univ.erase i := hu ▸ mem_union_left _ (mem_singleton_self j)
  refine ⟨j, (mem_erase.mp hj).1.symm, ?_⟩
  rw [p, sum_eq_single i, N.symm i j]
  · intro k _ hki
    have hk : k ∈ ({j} : Finset Idx) ∪ T := by
      rw [hu]
      exact mem_erase_of_ne_of_mem hki (mem_univ k)
    rcases mem_union.mp hk with he | he
    · rw [mem_singleton.mp he, N.zero]
    · exact hz j (mem_singleton_self j) k he
  · simp

theorem isolated (N : Network) {i : Idx} (hs : N.separates i) :
    ∃ j, i ≠ j ∧ N.p i = N.p j + N.cut i j := by
  obtain ⟨S,T,hS,hT,hd,hu,hz⟩ := hs
  have he := card_union_of_disjoint hd
  rw [hu, card_erase_of_mem (mem_univ i), card_univ] at he
  have hn : S.card = 1 ∨ T.card = 1 := by
    have := card_pos.mpr hS
    have := card_pos.mpr hT
    change 4 - 1 = _ at he
    omega
  have ex : ∃ j, i ≠ j ∧ N.p j = N.link i j := by
    rcases hn with h | h
    · exact N.singleton_side h hu hz
    · rw [union_comm] at hu
      exact N.singleton_side h hu fun j hj k hk => (N.symm j k).trans (hz k hk j hj)
  obtain ⟨j,hj,heq⟩ := ex
  refine ⟨j,hj,?_⟩
  unfold cut
  linarith only [heq]

end Network
end FourEqualAreas.Lower
