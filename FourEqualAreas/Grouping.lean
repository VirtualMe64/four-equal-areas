import FourEqualAreas.Weights
import FourEqualAreas.PathData

/-! The smaller components are grouped by positive contact, independently
of their original colors. Every group is assigned to a core with which it
shares the most length. Singleton classes for the cores contribute zero. -/

noncomputable section
open Finset
namespace FourEqualAreas
open Lower

variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D}

def coreOf (D : ∀ i, Division (A i)) (i : Idx) : Piece D :=
  ⟨i,(D i).color.core⟩

def minors (D : ∀ i, Division (A i)) : Finset (Piece D) :=
  univ.filter fun c => c.2 ≠ (D c.1).color.core

@[simp] theorem mem_minors (c : Piece D) :
    c ∈ minors D ↔ c.2 ≠ (D c.1).color.core := by simp [minors]

theorem sum_minors (f : Piece D → ℝ) :
    ∑ c ∈ minors D, f c = ∑ i, ∑ j ∈ univ.erase (D i).color.core, f ⟨i,j⟩ := by
  rw [minors,sum_filter,Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  congr 1
  ext j
  simp

theorem split_components (f : Piece D → ℝ) :
    ∑ c, f c = (∑ c ∈ minors D, f c) + ∑ i, f (coreOf D i) := by
  rw [sum_minors,Fintype.sum_sigma,← sum_add_distrib]
  exact sum_congr rfl fun i _ => (sum_erase_add _ _ (mem_univ (D i).color.core)).symm

namespace EdgeMesh.Pairing
variable (P : M.Pairing)

def adjacentMinor (c d : Piece D) :=
  c ∈ minors D ∧ d ∈ minors D ∧ 0 < P.weight c d

abbrev Groups := Quotient (Relation.EqvGen.setoid P.adjacentMinor)

def number := Nat.card P.Groups

def numbering : P.Groups ≃ Fin P.number := Finite.equivFin _

def group (c : Piece D) := P.numbering (Quotient.mk _ c)

theorem group_iff (c d : Piece D) :
    P.group c = P.group d ↔ Relation.EqvGen P.adjacentMinor c d := by
  unfold group
  rw [P.numbering.injective.eq_iff]
  exact Quotient.eq

def block (g : Fin P.number) := (minors D).filter fun c => P.group c = g

def share (g : Fin P.number) (i : Idx) := ∑ c ∈ P.block g, P.weight c (coreOf D i)

theorem best (g : Fin P.number) : ∃ i, ∀ k, P.share g k ≤ P.share g i := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (P.share g) univ_nonempty
  exact ⟨i,fun k => hi k (mem_univ _)⟩

def contacts : Contacts where
  n := P.number
  share := P.share
  chosen := fun g => (P.best g).choose
  maximal := fun g => (P.best g).choose_spec
  nonneg := fun _ _ => sum_nonneg fun _ _ => P.nonneg _ _
  b := (∑ c ∈ minors D, ∑ d ∈ minors D, P.weight c d) / 2
  b_nonneg := div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => P.nonneg _ _) (by norm_num)

def owner (c : Piece D) : Idx :=
  if c ∈ minors D then P.contacts.chosen (P.group c) else c.1

@[simp] theorem owner_core (i : Idx) : P.owner (coreOf D i) = i := by
  simp [owner,coreOf]

theorem owner_adjacent {c d : Piece D} (h : P.adjacentMinor c d) :
    P.owner c = P.owner d := by
  have he := (P.group_iff c d).mpr (Relation.EqvGen.rel _ _ h)
  rw [owner,owner,if_pos h.1,if_pos h.2.1,he]

theorem small_cost :
    (∑ i, ∑ j ∈ univ.erase (D i).color.core, ∑ d, P.weight ⟨i,j⟩ d) =
      P.contacts.q + 2*P.contacts.b := by
  have hq : P.contacts.q = ∑ c ∈ minors D, ∑ i, P.weight c (coreOf D i) := by
    change (∑ g : Fin P.number, ∑ i, ∑ c ∈ P.block g, P.weight c (coreOf D i)) = _
    simp_rw [show ∀ g, (∑ i, ∑ c ∈ P.block g, P.weight c (coreOf D i)) =
      ∑ c ∈ P.block g, ∑ i, P.weight c (coreOf D i) from fun g => sum_comm]
    exact sum_fiberwise _ P.group _
  rw [← sum_minors (fun c => ∑ d, P.weight c d),hq]
  simp_rw [show ∀ c, (∑ d, P.weight c d) = _ from fun c => split_components (P.weight c)]
  rw [sum_add_distrib,add_comm]
  unfold contacts
  dsimp
  ring

end EdgeMesh.Pairing
end FourEqualAreas
