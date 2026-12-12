import FourEqualAreas.CoreReach
import Mathlib.Analysis.Convex.Topology

/-! Label a point of the closed square by every merged region incident to
it. Within an allowed set of labels one can join a point to any incident
component by a short straight segment. -/

noncomputable section
open Set Metric
namespace FourEqualAreas
open Lower
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D}

theorem piece_cover (D : ∀ i, Division (A i)) (ha : Admissible A) :
    square ⊆ ⋃ c : Piece D, closure (piece c) := by
  have hn := (piece_nonempty (coreOf D 0)).mono (piece_inside _)
  have hi : interior square ⊆ ⋃ c : Piece D, closure (piece c) := by
    intro z hz
    obtain ⟨i,h⟩ := mem_iUnion.mp (Division.cover_closure D ha hz)
    rw [Division.region,closure_iUnion_of_finite] at h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨⟨i,j⟩,hj⟩
  have hc := closure_minimal hi (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  rw [convex_square.closure_interior_eq_closure_of_nonempty_interior hn] at hc
  exact subset_closure.trans hc

namespace EdgeMesh.Pairing
variable (P : M.Pairing)

def tags (x : Plane) : Set Idx := P.owner '' {c | x ∈ closure (piece c)}

theorem tags_nonempty (ha : Admissible A) {x : Plane} (hx : x ∈ square) :
    (P.tags x).Nonempty := by
  obtain ⟨c,hc⟩ := mem_iUnion.mp (piece_cover D ha hx)
  exact ⟨_,c,hc,rfl⟩

theorem piece_carrier (ha : Admissible A) {S : Set Idx} {c : Piece D}
    (hc : P.owner c ∈ S) : piece c ⊆ carrier P.tags S := by
  intro z hz
  have hi := interior_subset (piece_inside c hz)
  refine ⟨hi,P.tags_nonempty ha hi,?_⟩
  rintro _ ⟨d,hd,rfl⟩
  have he : c = d := by
    by_contra hn
    exact disjoint_left.mp ((mesh_pieces_disjoint ha hn).closure_right (piece_open c)) hz hd
  exact he ▸ hc

theorem local_join (ha : Admissible A) {S : Set Idx} {x : Plane} {c : Piece D}
    (hx : x ∈ carrier P.tags S) (hc : x ∈ closure (piece c)) :
    ∃ y ∈ piece c, JoinedIn (carrier P.tags S) x y := by
  let V := patchUnion {d : Piece D | P.owner d ∉ S}
  have hv : x ∈ Vᶜ := by
    intro h
    obtain ⟨d,hd,h'⟩ := mem_iUnion₂.mp h
    exact hd (hx.2.2 ⟨d,h',rfl⟩)
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp (patchUnion_closed _).isOpen_compl x hv
  obtain ⟨y,hy,hc'⟩ := mem_closure_iff.mp hc _ isOpen_ball (mem_ball_self hr)
  have hs : ball x r ∩ square ⊆ carrier P.tags S := by
    rintro z ⟨hz,hz'⟩
    refine ⟨hz',P.tags_nonempty ha hz',?_⟩
    rintro _ ⟨d,hd,rfl⟩
    by_contra hn
    exact hb hz (mem_iUnion₂.mpr ⟨d,hn,hd⟩)
  have hx' : x ∈ ball x r ∩ square := ⟨mem_ball_self hr,hx.1⟩
  have hy' : y ∈ ball x r ∩ square := ⟨hy,interior_subset (piece_inside c hc')⟩
  have hp := ((convex_ball x r).inter convex_square).isPathConnected ⟨x,hx'⟩
  exact ⟨y,hc',(hp.joinedIn _ hx' _ hy').mono hs⟩

theorem joint (ha : Admissible A) {c d : Piece D} (h : 0 < P.weight c d)
    {S : Set Idx} (hc : P.owner c ∈ S) (hd : P.owner d ∈ S) :
    ∃ x ∈ piece c, ∃ y ∈ piece d, JoinedIn (carrier P.tags S) x y := by
  obtain ⟨e,rfl,rfl⟩ := (P.positive c d).mp h
  obtain ⟨z,hz⟩ := (M.edge e).infinite.nonempty
  have hz' : z ∈ (M.edge (P.mate e)).segment := P.common e ▸ hz
  have hi := interior_subset ((M.bounds e) hz).1
  have hne : e.1 ≠ (P.mate e).1 := fun h' => P.colors e (congrArg Sigma.fst h')
  have htag : z ∈ carrier P.tags S := by
    refine ⟨hi,P.tags_nonempty ha hi,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    by_cases he : e.1 = b
    · exact he ▸ hc
    by_cases hf : (P.mate e).1 = b
    · exact hf ▸ hd
    exact False.elim (StraightEdge.no_third (M.bounds e) (M.bounds (P.mate e)) hz hz'
      (mesh_pieces_disjoint ha hne) (piece_open b)
      (mesh_pieces_disjoint ha he) (mesh_pieces_disjoint ha hf) hb)
  obtain ⟨x,hx,h₁⟩ := P.local_join ha htag (StraightEdge.frontier_mem (M.bounds e) hz).1
  obtain ⟨y,hy,h₂⟩ := P.local_join ha htag (StraightEdge.frontier_mem (M.bounds (P.mate e)) hz').1
  exact ⟨x,hx,y,hy,h₁.symm.trans h₂⟩

end EdgeMesh.Pairing
end FourEqualAreas
