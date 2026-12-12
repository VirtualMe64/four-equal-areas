import FourEqualAreas.Carriers

/-! Construct a contact map on the original square for the four merged
regions, using the contact weights and the chosen assignment. -/

noncomputable section
open Set
namespace FourEqualAreas.EdgeMesh.Pairing
open Lower
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D} (P : M.Pairing)

theorem connected (ha : Admissible A) (i : Idx) : IsPathConnected (carrier P.tags {i}) := by
  obtain ⟨a,ha'⟩ := piece_nonempty (coreOf D i)
  refine ⟨a,P.piece_carrier ha (show P.owner (coreOf D i) ∈ ({i} : Set Idx)
    from P.owner_core i) ha',?_⟩
  let Q (c : Piece D) := ∀ y ∈ piece c, JoinedIn (carrier P.tags {i}) a y
  have travel (c : Piece D) (hc : P.owner c = i) :
      ∀ x ∈ piece c, ∀ y ∈ piece c, JoinedIn (carrier P.tags {i}) x y := by
    intro x hx y hy
    exact (((D c.1).connected c.2).joinedIn x hx y hy).mono
      (P.piece_carrier ha (show P.owner c ∈ ({i} : Set Idx) from hc))
  have hcore : Q (coreOf D i) := travel _ (P.owner_core i) a ha'
  have step (c d : Piece D) (hc : P.owner c = i) (hd : P.owner d = i)
      (h : 0 < P.weight c d) (hq : Q c) : Q d := by
    obtain ⟨x,hx,y,hy,hxy⟩ := P.joint ha h (S := {i}) hc hd
    exact fun z hz => ((hq x hx).trans hxy).trans (travel d hd y hy z hz)
  intro x hx
  obtain ⟨_,c,hc,rfl⟩ := hx.2.1
  have hi : P.owner c = i := hx.2.2 ⟨c,hc,rfl⟩
  obtain ⟨y,hy,hxy⟩ := P.local_join ha hx (show x ∈ closure (piece c) from hc)
  exact (P.owner_induction ha i Q hcore step c hi y hy).trans hxy.symm

theorem network_positive (i j : Idx) :
    0 < P.network.link i j ↔
      i ≠ j ∧ ∃ c d, P.owner c = i ∧ P.owner d = j ∧ 0 < P.weight c d := by
  have hn (c d : Piece D) : 0 ≤ P.kept c d := ite_nonneg le_rfl (P.nonneg _ _)
  constructor
  · intro h
    have hne : i ≠ j := by
      rintro rfl
      rw [P.network.zero] at h
      exact lt_irrefl _ h
    change 0 < ∑ c ∈ P.members i, ∑ d ∈ P.members j, P.kept c d at h
    obtain ⟨c,hc,hc'⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun _ _ => Finset.sum_nonneg fun _ _ => hn _ _)).mp h
    obtain ⟨d,hd,h'⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => hn _ _)).mp hc'
    have he := (Finset.mem_filter.mp hc).2
    have hf := (Finset.mem_filter.mp hd).2
    exact ⟨hne,c,d,he,hf,by simpa [kept,he,hf,hne] using h'⟩
  · rintro ⟨hne,c,d,hc,hd,h⟩
    change 0 < ∑ c ∈ P.members i, ∑ d ∈ P.members j, P.kept c d
    apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => hn _ _)
    refine ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩,?_⟩
    apply Finset.sum_pos' (fun _ _ => hn _ _)
    exact ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩,by simpa [kept,hc,hd,hne] using h⟩

def contactMap (ha : Admissible A) : ContactMap P.network where
  tags := P.tags
  connected := P.connected ha
  contact := by
    intro i j h
    obtain ⟨_,c,d,hc,hd,h'⟩ := (P.network_positive i j).mp h
    obtain ⟨x,hx,y,hy,hxy⟩ := P.joint ha h' (S := {i,j}) (by simp [hc]) (by simp [hd])
    exact ⟨x,P.piece_carrier ha (S := {i}) hc hx,y,P.piece_carrier ha (S := {j}) hd hy,hxy⟩

end FourEqualAreas.EdgeMesh.Pairing
