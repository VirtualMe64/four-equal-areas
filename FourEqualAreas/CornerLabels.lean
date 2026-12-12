import FourEqualAreas.MergedPaths

/-! The generic corner condition selects exactly one original component
at each vertex, hence one merged label. Count actual vertices of each label. -/

noncomputable section
open Set Metric MeasureTheory
namespace FourEqualAreas
open Lower
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D}

theorem corner_coordinates (k : Idx) (i : Fin 2) : corner k i = 0 ∨ corner k i = 1 := by
  fin_cases k <;> fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem corner_inside (k : Idx) : corner k ∈ square := by
  intro i
  rcases corner_coordinates k i with h | h <;> simp [h]

theorem corner_component (D : ∀ i, Division (A i)) (ha : PolygonPartition A) (k : Idx) :
    ∃! c : Piece D, corner k ∈ closure (piece c) := by
  obtain ⟨i,r,hr,h⟩ := ha.corners _ (corner_coordinates k)
  let U := interior square ∩ ball (corner k) r
  have ho : IsOpen U := isOpen_interior.inter isOpen_ball
  have he : (square ∩ ball (corner k) r : Set Plane) ≤ᵐ[volume] A i := ae_le_set.mpr h
  have hu : U ≤ᵐ[volume] (D i).region := by
    filter_upwards [he,(D i).cover] with z hz hz' hzu
    exact (propext_iff.mp hz').mpr (hz ⟨interior_subset hzu.1,hzu.2⟩)
  have hs : U ⊆ ⋃ j, (D i).part j := by
    have ht := interior_maximal (Arrangement.open_le_closure ho hu) ho
    unfold Division.region at ht
    rwa [(D i).regular] at ht
  have hm (c : Piece D) (hc : corner k ∈ closure (piece c)) : (U ∩ piece c).Nonempty := by
    obtain ⟨x,hx,hc'⟩ := mem_closure_iff.mp hc _ isOpen_ball (mem_ball_self hr)
    exact ⟨x,⟨piece_inside c hc',hx⟩,hc'⟩
  obtain ⟨c,hc⟩ := mem_iUnion.mp (piece_cover D ha.admissible (corner_inside k))
  obtain ⟨x,hx,_⟩ := hm c hc
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hs hx)
  have hv := (convex_square.interior.inter (convex_ball (corner k) r)).isPreconnected
  have hw : U ⊆ (D i).part j := (D i).preconnected_in_one hv hs j ⟨x,hx,hj⟩
  have unique (d : Piece D) (hd : corner k ∈ closure (piece d)) : d = ⟨i,j⟩ := by
    obtain ⟨y,hy,hy'⟩ := hm d hd
    by_contra hn
    exact disjoint_left.mp (mesh_pieces_disjoint ha.admissible hn) hy' (hw hy)
  exact ⟨c,hc,fun d hd => (unique d hd).trans (unique c hc).symm⟩

namespace EdgeMesh.Pairing
variable (P : M.Pairing) (ha : PolygonPartition A)

def label (k : Idx) : Idx := P.owner (corner_component D ha k).exists.choose

theorem vertex (k : Idx) : corner k ∈ carrier P.tags {P.label ha k} := by
  have h := corner_component D ha k
  refine ⟨corner_inside k,P.tags_nonempty ha.admissible (corner_inside k),?_⟩
  rintro _ ⟨c,hc,rfl⟩
  exact congrArg P.owner (h.unique hc h.exists.choose_spec)

def count (i : Idx) := (Finset.univ.filter fun k => P.label ha k = i).card

theorem count_total : ∑ i, P.count ha i = 4 := by
  unfold count
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp [Idx]

theorem label_bijective (h : ∀ i, P.count ha i = 1) : Function.Bijective (P.label ha) := by
  have hf (i) : ∃ k, (Finset.univ.filter fun j => P.label ha j = i) = {k} :=
    Finset.card_eq_one.mp (h i)
  constructor
  · intro a b hab
    obtain ⟨k,hk⟩ := hf (P.label ha b)
    have hu (j) (hj : P.label ha j = P.label ha b) : j = k :=
      Finset.mem_singleton.mp (hk ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
    exact (hu a hab).trans (hu b rfl).symm
  · intro i
    obtain ⟨k,hk⟩ := hf i
    have hm : k ∈ Finset.univ.filter fun j => P.label ha j = i := by simp [hk]
    exact ⟨k,(Finset.mem_filter.mp hm).2⟩

def placement (h : ∀ i, P.count ha i = 1) : Placement P.network where
  toContactMap := P.contactMap ha.admissible
  order := Equiv.ofBijective (P.label ha) (P.label_bijective ha h)
  vertex := P.vertex ha

theorem opposite_absent (h : ∀ i, P.count ha i = 1) :
    P.network.link (P.label ha 0) (P.label ha 2) = 0 ∨
    P.network.link (P.label ha 1) (P.label ha 3) = 0 :=
  (P.placement ha h).absent

end EdgeMesh.Pairing
end FourEqualAreas
