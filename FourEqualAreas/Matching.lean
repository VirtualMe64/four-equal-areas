import FourEqualAreas.Neighbors

/-! A polygonal mesh gives a finite set of directed sides. Each side has
exactly one mate of a different color, with the same geometric segment. -/

noncomputable section
open Set MeasureTheory

namespace FourEqualAreas

abbrev Piece {A : Cells} (D : ∀ i, Division (A i)) := Σ i, Fin (D i).color.n

def piece {A : Cells} {D : ∀ i, Division (A i)} (c : Piece D) := (D c.1).part c.2

theorem mesh_pieces_disjoint {A : Cells} {D : ∀ i, Division (A i)} (ha : Admissible A)
    {c d : Piece D} (hn : c ≠ d) : Disjoint (piece c) (piece d) := by
  obtain ⟨i,j⟩ := c
  obtain ⟨k,l⟩ := d
  by_cases h : i = k
  · subst k
    exact (D i).disjoint (show j ≠ l from fun h' => hn (h' ▸ rfl))
  · exact (Division.colors_disjoint D ha h).mono ((D i).part_subset j) ((D k).part_subset l)

namespace EdgeMesh

variable {A : Cells} {D : ∀ i, Division (A i)} (M : EdgeMesh D)

abbrev Side := Σ c : Piece D, Fin (M.lists c.1 c.2).n

def edge (e : M.Side) := (M.lists e.1.1 e.1.2).edge e.2

theorem bounds (e : M.Side) : (M.edge e).Bounds (piece e.1) :=
  (M.lists e.1.1 e.1.2).bounds e.2

theorem shared_point {e f : M.Side} {x : Plane} (he : x ∈ (M.edge e).segment)
    (hf : x ∈ (M.edge f).segment) : (M.edge e).segment = (M.edge f).segment := by
  rcases M.aligned e.1.1 e.1.2 e.2 f.1.1 f.1.2 f.2 with h | h
  · exact h
  · exact False.elim (disjoint_left.mp h he hf)

theorem same_owner {e f : M.Side} (hs : (M.edge e).segment = (M.edge f).segment)
    (ho : e.1 = f.1) : e = f := by
  obtain ⟨c,k⟩ := e
  obtain ⟨d,l⟩ := f
  change c = d at ho
  subst d
  by_cases h : k = l
  · subst l
    rfl
  obtain ⟨x,hx⟩ := (M.edge ⟨c,k⟩).infinite.nonempty
  have hx' : x ∈ (M.edge ⟨c,l⟩).segment := hs ▸ hx
  exact False.elim (disjoint_left.mp ((M.lists c.1 c.2).disjoint h) hx hx')

/-- Pick a point outside every finite exceptional set. The other color
there contributes an edge containing that point, which must coincide. -/
theorem other (ha : Admissible A) (e : M.Side) :
    ∃ f : M.Side, e.1.1 ≠ f.1.1 ∧ (M.edge e).segment = (M.edge f).segment := by
  let V := ⋃ i, ⋃ j, ((interior square ∩ frontier ((D i).part j)) \
    ⋃ k, ((M.lists i j).edge k).segment)
  have hv : V.Finite := finite_iUnion fun i => finite_iUnion fun j => (M.lists i j).complete
  obtain ⟨x,hx,hxv⟩ := (M.edge e).infinite.exists_notMem_finite hv
  have hi := ((M.bounds e) hx).1
  have hf := StraightEdge.frontier_mem (M.bounds e) hx
  obtain ⟨i,j,hn,hj⟩ := Division.other_color D ha hi hf
  have h : x ∈ ⋃ k, ((M.lists i j).edge k).segment := by
    by_contra h'
    exact hxv (mem_iUnion₂.mpr ⟨i,j,⟨hi,hj⟩,h'⟩)
  obtain ⟨k,hk⟩ := mem_iUnion.mp h
  exact ⟨⟨⟨i,j⟩,k⟩,hn,M.shared_point hx hk⟩

theorem unique_other (ha : Admissible A) {e f g : M.Side} (hf : e ≠ f) (hg : e ≠ g)
    (hs : (M.edge e).segment = (M.edge f).segment)
    (ht : (M.edge e).segment = (M.edge g).segment) : f = g := by
  by_contra hn
  have h₁ := mesh_pieces_disjoint ha (show e.1 ≠ f.1 from fun h => hf (M.same_owner hs h))
  have h₂ := mesh_pieces_disjoint ha (show e.1 ≠ g.1 from fun h => hg (M.same_owner ht h))
  have h₃ := mesh_pieces_disjoint ha (show f.1 ≠ g.1 from fun h => hn (M.same_owner (hs.symm.trans ht) h))
  obtain ⟨x,hx⟩ := (M.edge e).infinite.nonempty
  have hx' : x ∈ (M.edge f).segment := hs ▸ hx
  have hx'' : x ∈ (M.edge g).segment := ht ▸ hx
  exact StraightEdge.no_third (M.bounds e) (M.bounds f) hx hx' h₁ ((D g.1.1).opened g.1.2)
    h₂ h₃ (StraightEdge.frontier_mem (M.bounds g) hx'').1

/-- A fixed-point-free, length-preserving pairing of all directed sides. -/
structure Pairing where
  mate : M.Side → M.Side
  colors : ∀ e, e.1.1 ≠ (mate e).1.1
  common : ∀ e, (M.edge e).segment = (M.edge (mate e)).segment
  unique : ∀ e f, e ≠ f → (M.edge e).segment = (M.edge f).segment → mate e = f
  twice : Function.Involutive mate
  equal_length : ∀ e, (M.edge e).len = (M.edge (mate e)).len

theorem pairing (ha : Admissible A) : Nonempty M.Pairing := by
  choose m hc hs using M.other ha
  have hn (e : M.Side) : e ≠ m e := fun h => hc e (congrArg (fun f : M.Side => f.1.1) h)
  have hu (e f : M.Side) (h : e ≠ f) (he : (M.edge e).segment = (M.edge f).segment) :
      m e = f := M.unique_other ha (hn e) h (hs e) he
  refine ⟨⟨m,hc,hs,hu,fun e => hu (m e) e (hn e).symm (hs e).symm,?_⟩⟩
  intro e
  rw [← (M.edge e).diameter,hs, (M.edge (m e)).diameter]

end EdgeMesh
end FourEqualAreas
