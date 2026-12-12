import FourEqualAreas.ContactCut

/-! Every occupied group of minor components has a positive contact
with its chosen core. Therefore the fibers of the new labeling are
connected in the contact graph. -/

noncomputable section
open Finset
namespace FourEqualAreas.EdgeMesh.Pairing
open Lower
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D} (P : M.Pairing)

theorem touches_core (ha : Admissible A) (g : Fin P.number) (h : (P.block g).Nonempty) :
    ∃ c ∈ P.block g, 0 < P.weight c (coreOf D (P.contacts.chosen g)) := by
  have hn : coreOf D 0 ∉ P.block g := by simp [block,coreOf]
  obtain ⟨c,hc,d,hd,hcd⟩ := P.cut_positive ha (S := ↑(P.block g)) h ⟨coreOf D 0, hn⟩
  have hcm := mem_filter.mp (show c ∈ P.block g from hc)
  have hdm : d ∉ minors D := by
    intro hm
    have he := (P.group_iff c d).mpr (Relation.EqvGen.rel _ _ ⟨hcm.1,hm,hcd⟩)
    exact hd (mem_filter.mpr ⟨hm,he.symm.trans hcm.2⟩)
  have he : d = coreOf D d.1 := by
    obtain ⟨i,j⟩ := d
    simp [coreOf] at hdm ⊢
    exact hdm
  have hp : 0 < P.share g d.1 := by
    apply sum_pos' (fun _ _ => P.nonneg _ _)
    exact ⟨c,hc,by rwa [← he]⟩
  have hp' : 0 < P.share g (P.contacts.chosen g) :=
    hp.trans_le (P.contacts.maximal g d.1)
  exact (sum_pos_iff_of_nonneg (fun _ _ => P.nonneg _ _)).mp hp'

theorem owner_induction (ha : Admissible A) (i : Idx) (Q : Piece D → Prop)
    (hcore : Q (coreOf D i))
    (step : ∀ c d, P.owner c = i → P.owner d = i → 0 < P.weight c d → Q c → Q d)
    (c : Piece D) (hc : P.owner c = i) : Q c := by
  have transport (x y : Piece D) (h : Relation.EqvGen P.adjacentMinor x y) :
      P.owner x = P.owner y ∧ (P.owner x = i → (Q x ↔ Q y)) := by
    induction h with
    | rel x y h =>
      have e := P.owner_adjacent h
      exact ⟨e,fun hx => ⟨step x y hx (e.symm.trans hx) h.2.2,
        step y x (e.symm.trans hx) hx (by rw [P.symm]; exact h.2.2)⟩⟩
    | refl x => exact ⟨rfl,fun _ => Iff.rfl⟩
    | symm x y _ ih => exact ⟨ih.1.symm,fun hy => (ih.2 (ih.1.trans hy)).symm⟩
    | trans x y z _ _ ih jk =>
      exact ⟨ih.1.trans jk.1,fun hx => (ih.2 hx).trans (jk.2 (ih.1.symm.trans hx))⟩
  by_cases hm : c ∈ minors D
  · obtain ⟨d,hd,hp⟩ := P.touches_core ha (P.group c) ⟨c,mem_filter.mpr ⟨hm,rfl⟩⟩
    have ht := transport d c ((P.group_iff d c).mp (mem_filter.mp hd).2)
    have hd' := ht.1.trans hc
    have he : P.contacts.chosen (P.group c) = i := by simpa only [owner,if_pos hm] using hc
    rw [he,P.symm] at hp
    exact (ht.2 hd').mp (step _ _ (P.owner_core i) hd' hp hcore)
  · rw [owner,if_neg hm] at hc
    subst i
    obtain ⟨k,j⟩ := c
    simp [coreOf] at hm hcore
    subst j
    exact hcore

end FourEqualAreas.EdgeMesh.Pairing
