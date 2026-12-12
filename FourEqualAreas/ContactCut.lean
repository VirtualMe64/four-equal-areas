import FourEqualAreas.SquareSeparation

/-! Every nontrivial cut of the component graph crosses an edge of positive
length. This excludes groups connected to the rest only by point contacts. -/

noncomputable section
open Set
namespace FourEqualAreas
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D}

theorem piece_open (c : Piece D) : IsOpen (piece c) := (D c.1).opened c.2

theorem piece_inside (c : Piece D) : piece c ⊆ interior square :=
  interior_maximal ((D c.1).contained c.2) (piece_open c)

theorem piece_nonempty (c : Piece D) : (piece c).Nonempty :=
  ((D c.1).connected c.2).isConnected.nonempty

def patchUnion (S : Set (Piece D)) := ⋃ c ∈ S, closure (piece c)

theorem patchUnion_closed (S : Set (Piece D)) : IsClosed (patchUnion S) :=
  (Set.toFinite S).isClosed_biUnion fun _ _ => isClosed_closure

theorem patchUnion_inside {S : Set (Piece D)} {c : Piece D} (hc : c ∈ S) :
    piece c ⊆ interior square ∩ patchUnion S :=
  fun _ hx => ⟨piece_inside c hx,mem_iUnion₂.mpr ⟨c,hc,subset_closure hx⟩⟩

theorem patchUnion_cover (ha : Admissible A) (S : Set (Piece D)) :
    interior square ⊆ patchUnion S ∪ patchUnion Sᶜ := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (Division.cover_closure D ha hx)
  rw [Division.region,closure_iUnion_of_finite] at hi
  obtain ⟨j,hj⟩ := mem_iUnion.mp hi
  by_cases h : (⟨i,j⟩ : Piece D) ∈ S
  · exact Or.inl (mem_iUnion₂.mpr ⟨⟨i,j⟩,h,hj⟩)
  · exact Or.inr (mem_iUnion₂.mpr ⟨⟨i,j⟩,h,hj⟩)

namespace EdgeMesh

def exceptional (M : EdgeMesh D) := ⋃ c : Piece D, ((interior square ∩ frontier (piece c)) \
  ⋃ k, ((M.lists c.1 c.2).edge k).segment)

theorem exceptional_finite (M : EdgeMesh D) : M.exceptional.Finite :=
  finite_iUnion fun c => (M.lists c.1 c.2).complete

theorem side_at (ha : Admissible A) {x : Plane} (hx : x ∈ interior square)
    (hv : x ∉ M.exceptional) {c d : Piece D} (hn : c ≠ d)
    (hc : x ∈ closure (piece c)) (hd : x ∈ closure (piece d)) :
    ∃ e : M.Side, e.1 = c ∧ x ∈ (M.edge e).segment := by
  have hf : x ∈ frontier (piece c) :=
    ⟨hc,fun h => disjoint_left.mp ((mesh_pieces_disjoint ha hn).closure_right (piece_open c))
      (interior_subset h) hd⟩
  have he : x ∈ ⋃ k, ((M.lists c.1 c.2).edge k).segment := by
    by_contra h
    exact hv (mem_iUnion.mpr ⟨c,⟨hx,hf⟩,h⟩)
  obtain ⟨k,hk⟩ := mem_iUnion.mp he
  exact ⟨⟨c,k⟩,rfl,hk⟩

namespace Pairing
variable (P : M.Pairing)

theorem cut_positive (ha : Admissible A) {S : Set (Piece D)}
    (hs : S.Nonempty) (ht : Sᶜ.Nonempty) :
    ∃ c ∈ S, ∃ d ∈ Sᶜ, 0 < P.weight c d := by
  obtain ⟨a,ha'⟩ := hs
  obtain ⟨b,hb'⟩ := ht
  obtain ⟨x,hx,hs',ht',hv⟩ := square_contact (patchUnion_closed S) (patchUnion_closed Sᶜ)
    (patchUnion_cover ha S) (piece_open a) (piece_nonempty a) (patchUnion_inside ha')
    (piece_open b) (piece_nonempty b) (patchUnion_inside hb') M.exceptional_finite
  obtain ⟨c,hc,hxc⟩ := mem_iUnion₂.mp hs'
  obtain ⟨d,hd,hxd⟩ := mem_iUnion₂.mp ht'
  have hn : c ≠ d := fun h => hd (h ▸ hc)
  obtain ⟨e,he,hxe⟩ := side_at ha hx hv hn hxc hxd
  obtain ⟨f,hf,hxf⟩ := side_at ha hx hv hn.symm hxd hxc
  have hne : e ≠ f := fun h => hn (he.symm.trans ((congrArg Sigma.fst h).trans hf))
  have hp := P.unique e f hne (M.shared_point hxe hxf)
  exact ⟨c,hc,d,hd,(P.positive c d).mpr ⟨e,he,by rw [hp,hf]⟩⟩

end Pairing
end EdgeMesh
end FourEqualAreas
