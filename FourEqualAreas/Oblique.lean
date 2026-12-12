import FourEqualAreas.CornerFrame

/-! Slices in arbitrary directions and connectedness of the closed
merged region. A slice extremum in the square interior lies on a rim edge
unless the slice passes through an exceptional mesh point. -/
noncomputable section
open Set
namespace FourEqualAreas
open Lower
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D}
  {S : Finset (Piece D)} {x : Plane}

def excluded (D : ∀ i, Division (A i)) (f : Plane → ℝ) :=
  ⋃ c : Piece D, {sInf (f '' piece c),sSup (f '' piece c)}

theorem excluded_finite (D : ∀ i, Division (A i)) (f : Plane → ℝ) :
    (excluded D f).Finite := finite_iUnion fun _ => finite_singleton _ |>.insert _

theorem generic_value {f : Plane → ℝ} (hf : Continuous f) {t : ℝ} (ht : t ∉ excluded D f)
    (hx : x ∈ body S) (he : f x = t) : ∃ z ∈ bulk S, f z = t := by
  obtain ⟨c,hc,hx⟩ := body_mem.mp hx
  let V := f '' piece c
  have hn : V.Nonempty := (piece_nonempty c).image _
  have hb : V ⊆ f '' square := image_mono ((piece_inside c).trans interior_subset)
  have h₁ : t ≠ sInf V := fun h => ht (mem_iUnion.mpr ⟨c,Or.inl h⟩)
  have h₂ : t ≠ sSup V := fun h => ht (mem_iUnion.mpr ⟨c,Or.inr h⟩)
  have hh : t ∈ closure V := image_closure_subset_closure_image hf ⟨x,hx,he⟩
  have hm : t ∈ Icc (sInf V) (sSup V) :=
    closure_minimal (s := V) (t := Icc (sInf V) (sSup V)) (fun _ h => ⟨csInf_le ((square_compact.bddBelow_image hf.continuousOn).mono hb) h,
      le_csSup ((square_compact.bddAbove_image hf.continuousOn).mono hb) h⟩) isClosed_Icc hh
  obtain ⟨u,hu,hu'⟩ := exists_lt_of_csInf_lt hn (hm.1.lt_of_ne h₁.symm)
  obtain ⟨v,hv,hv'⟩ := exists_lt_of_lt_csSup hn (hm.2.lt_of_ne h₂)
  have hp : IsPreconnected V :=
    ((D c.1).connected c.2).isConnected.isPreconnected.image f hf.continuousOn
  obtain ⟨z,hz,hz'⟩ := hp.ordConnected.out hu hv (show t ∈ Icc u v from ⟨hu'.le,hv'.le⟩)
  exact ⟨z,bulk_mem.mpr ⟨c,hc,hz⟩,hz'⟩

theorem bulk_interior (S : Finset (Piece D)) : bulk S ⊆ interior (body S) :=
  interior_maximal ((bulk_inside S).trans inter_subset_right)
    (isOpen_biUnion fun c _ => piece_open c)

namespace EdgeMesh.Pairing
variable (P : M.Pairing)

theorem member_connected (ha : Admissible A) (r : Idx) :
    IsPreconnected (body (P.members r)) := by
  apply (P.connected ha r).isConnected.isPreconnected.subset_closure
  · intro z hz
    obtain ⟨k,hk⟩ := hz.2.1
    exact P.member_iff.mpr (mem_singleton_iff.mp (hz.2.2 hk) ▸ hk)
  · intro z hz
    obtain ⟨c,hc,he⟩ := body_mem.mp hz
    exact closure_mono (P.piece_carrier ha (S := {r}) (Finset.mem_filter.mp hc).2) he

theorem rim_out (ha : Admissible A) (hx : x ∈ body S)
    (hi : x ∈ interior square) (ho : x ∉ interior (body S)) (he : x ∉ M.exceptional) :
    ∃ e ∈ P.rim S, x ∈ (M.edge e).segment := by
  apply P.rim_at ha hi he hx
  by_contra h
  apply ho
  exact interior_maximal (fun z hz => (body_cover ha S (interior_subset hz.1)).resolve_right hz.2)
    (isOpen_interior.inter (body_closed Sᶜ).isOpen_compl) ⟨hi,h⟩

end EdgeMesh.Pairing

namespace Frame
variable (F : Frame)

def bad (M : EdgeMesh D) (a b : ℝ) :=
  excluded D (F.dot a b) ∪ F.dot a b '' M.exceptional ∪
    range (fun e : M.Side => F.dot a b (M.edge e).src)

theorem bad_finite (M : EdgeMesh D) (a b : ℝ) : (F.bad M a b).Finite :=
  ((excluded_finite _ _).union (M.exceptional_finite.image _)).union (finite_range _)

theorem unique {a b t : ℝ} (h : t ∉ F.bad M a b) {e : M.Side} {x y : Plane}
    (hx : x ∈ (M.edge e).segment) (hy : y ∈ (M.edge e).segment)
    (he : F.dot a b x = t) (hg : F.dot a b y = t) : x = y := by
  let L := M.edge e
  obtain ⟨s,_,hs⟩ := L.param hx
  obtain ⟨r,_,hr⟩ := L.param hy
  have eq (z : Plane) (u : ℝ) (hu : ∀ i, z i = Corner.line (L.src i) (L.dst i) u) :
      F.dot a b z = Corner.line (F.dot a b L.src) (F.dot a b L.dst) u := by
    have hh (i : Fin 2) (d : Bool) : Diagonal.flip d (z i) =
        Corner.line (Diagonal.flip d (L.src i)) (Diagonal.flip d (L.dst i)) u := by
      rw [hu i]
      cases d <;> simp [Diagonal.flip,Corner.line]
      ring
    unfold dot X Y
    rw [hh 0,hh 1]
    unfold Corner.line
    ring
  rw [eq x s hs,Corner.line] at he
  rw [eq y r hr,Corner.line] at hg
  have hn : F.dot a b L.dst - F.dot a b L.src ≠ 0 := by
    intro hh
    rw [hh,mul_zero,add_zero] at he
    exact h (Or.inr ⟨e,he⟩)
  have hh := mul_right_cancel₀ hn (add_left_cancel (he.trans hg.symm))
  ext i
  rw [hs i,hr i,hh]

theorem span {a b : ℝ} {L : StraightEdge} (hx : x ∈ L.segment) :
    F.dot a b x ∈ uIcc (F.dot a b L.src) (F.dot a b L.dst) := by
  obtain ⟨t,ht,he⟩ := F.dot_on hx a b
  rw [he,mem_uIcc]
  unfold Corner.line
  rcases le_total (F.dot a b L.src) (F.dot a b L.dst) with h|h
  · left; constructor <;> nlinarith [ht.1,ht.2]
  · right; constructor <;> nlinarith [ht.1,ht.2]

end Frame
end FourEqualAreas
