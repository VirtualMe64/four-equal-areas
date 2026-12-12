import FourEqualAreas.Grouping

/-! Exact accounting of the interfaces erased by the maximal-contact rule. -/

noncomputable section
open Finset
namespace FourEqualAreas.EdgeMesh.Pairing
open Lower
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D} (P : M.Pairing)

def erased (c d : Piece D) := if P.owner c = P.owner d then P.weight c d else 0

def kept (c d : Piece D) := if P.owner c = P.owner d then 0 else P.weight c d

theorem erased_symm (c d : Piece D) : P.erased c d = P.erased d c := by
  unfold erased
  rw [P.symm c d]
  simp only [eq_comm]

theorem erased_minor {c d : Piece D} (hc : c ∈ minors D) (hd : d ∈ minors D) :
    P.erased c d = P.weight c d := by
  by_cases h : 0 < P.weight c d
  · exact if_pos (P.owner_adjacent ⟨hc,hd,h⟩)
  · simp [erased,le_antisymm (le_of_not_gt h) (P.nonneg c d)]

theorem erased_core (i j : Idx) : P.erased (coreOf D i) (coreOf D j) = 0 := by
  simp only [erased,owner_core]
  split
  · subst j
    exact P.same_color rfl
  · rfl

theorem erased_cross :
    (∑ c ∈ minors D, ∑ i, P.erased c (coreOf D i)) =
      ∑ g : Fin P.contacts.n, P.contacts.share g (P.contacts.chosen g) := by
  rw [← sum_fiberwise (minors D) P.group]
  refine sum_congr rfl fun g _ => sum_congr rfl fun c hc => ?_
  obtain ⟨hm,hg⟩ := mem_filter.mp hc
  simp only [erased,owner_core]
  simp only [sum_ite_eq,mem_univ,if_true]
  rw [owner,if_pos hm,hg]

theorem erased_total : (∑ c, ∑ d, P.erased c d) = 2*P.contacts.removed := by
  have hm : (∑ c ∈ minors D, ∑ d ∈ minors D, P.erased c d) = 2*P.contacts.b := by
    have he : (∑ c ∈ minors D, ∑ d ∈ minors D, P.erased c d) =
        ∑ c ∈ minors D, ∑ d ∈ minors D, P.weight c d :=
      sum_congr rfl fun _ hc => sum_congr rfl fun _ hd => P.erased_minor hc hd
    rw [he]
    unfold contacts
    dsimp
    ring
  have hc : (∑ i, ∑ d ∈ minors D, P.erased (coreOf D i) d) =
      ∑ c ∈ minors D, ∑ i, P.erased c (coreOf D i) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => P.erased_symm _ _
  rw [split_components (fun c => ∑ d, P.erased c d)]
  simp_rw [show ∀ c, (∑ d, P.erased c d) = _ from fun c => split_components (P.erased c)]
  rw [sum_add_distrib,sum_add_distrib,hm,hc]
  simp only [P.erased_core,sum_const_zero,add_zero,P.erased_cross,Contacts.removed]
  ring

def members (i : Idx) := univ.filter fun c => P.owner c = i

def network : Network where
  link i j := ∑ c ∈ P.members i, ∑ d ∈ P.members j, P.kept c d
  symm i j := by
    rw [sum_comm]
    refine sum_congr rfl fun d _ => sum_congr rfl fun c _ => ?_
    unfold kept
    rw [P.symm c d]
    simp only [eq_comm]
  zero i := by
    apply sum_eq_zero
    intro c hc
    apply sum_eq_zero
    intro d hd
    exact if_pos ((mem_filter.mp hc).2.trans (mem_filter.mp hd).2.symm)
  nonneg _ _ := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    ite_nonneg le_rfl (P.nonneg _ _)

theorem network_row (i : Idx) :
    P.network.p i = ∑ c ∈ P.members i, ∑ d, P.kept c d := by
  change (∑ j, ∑ c ∈ P.members i, ∑ d ∈ P.members j, P.kept c d) = _
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_fiberwise univ P.owner (P.kept c)

theorem reassignment :
    (∑ i, P.network.p i) + 2*P.contacts.removed = ∑ c, ∑ d, P.weight c d := by
  have h : (∑ i, P.network.p i) = ∑ c, ∑ d, P.kept c d := by
    simp_rw [P.network_row]
    exact sum_fiberwise univ P.owner _
  rw [h,← P.erased_total,← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  unfold kept erased
  split <;> simp

def area (i : Idx) := ∑ c ∈ P.members i, (D c.1).color.size c.2

theorem contains (i : Idx) : (D i).color.a ≤ P.area i := by
  have h : coreOf D i ∈ P.members i := mem_filter.mpr ⟨mem_univ _,P.owner_core i⟩
  exact single_le_sum (f := fun c : Piece D => (D c.1).color.size c.2)
    (fun c _ => (D c.1).color.nonneg c.2) h

theorem full : ∑ i, P.area i = 1 := by
  unfold area members
  rw [sum_fiberwise,Fintype.sum_sigma]
  simp only [Color.quarter]
  norm_num

end FourEqualAreas.EdgeMesh.Pairing
