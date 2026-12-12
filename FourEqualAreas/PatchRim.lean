import FourEqualAreas.PatchSet

/-! Directed edges of a cut in the component graph. The cost counts
each crossing exactly once, from the selected side of the cut. -/

noncomputable section
open Set MeasureTheory
namespace FourEqualAreas.EdgeMesh.Pairing
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D} (P : M.Pairing)
  {S T : Finset (Piece D)}

def rim (S : Finset (Piece D)) :=
  Finset.univ.filter fun e : M.Side => e.1 ∈ S ∧ (P.mate e).1 ∉ S

def cost (S : Finset (Piece D)) := ∑ c ∈ S, ∑ d ∈ Sᶜ, P.weight c d

theorem rim_mem {e : M.Side} : e ∈ P.rim S ↔ e.1 ∈ S ∧ (P.mate e).1 ∉ S := by
  simp [rim]

theorem cost_nonneg (S : Finset (Piece D)) : 0 ≤ P.cost S :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => P.nonneg _ _

theorem cost_compl (S : Finset (Piece D)) : P.cost Sᶜ = P.cost S := by
  rw [cost,cost,compl_compl,Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => P.symm _ _

theorem cost_rim (S : Finset (Piece D)) : P.cost S = ∑ e ∈ P.rim S, (M.edge e).len := by
  unfold cost weight rim
  rw [Finset.sum_filter]
  simp_rw [show ∀ c : Piece D, (∑ d ∈ Sᶜ, ∑ e : M.Side,
      if e.1 = c ∧ (P.mate e).1 = d then (M.edge e).len else 0) =
      ∑ e : M.Side, ∑ d ∈ Sᶜ,
        if e.1 = c ∧ (P.mate e).1 = d then (M.edge e).len else 0 from fun c => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [ite_and,Finset.sum_ite_eq,Finset.mem_compl]

theorem rim_inside {e : M.Side} (he : e ∈ P.rim S) :
    (M.edge e).segment ⊆ body S ∩ body Sᶜ := by
  intro x hx
  obtain ⟨hc,hd⟩ := (P.rim_mem.mp he)
  exact ⟨body_mem.mpr ⟨e.1,hc,(StraightEdge.frontier_mem (M.bounds e) hx).1⟩,
    body_mem.mpr ⟨(P.mate e).1,Finset.mem_compl.mpr hd,
      (StraightEdge.frontier_mem (M.bounds (P.mate e)) (P.common e ▸ hx)).1⟩⟩

theorem rim_endpoints {e : M.Side} (he : e ∈ P.rim S) :
    (M.edge e).src ∈ body S ∧ (M.edge e).dst ∈ body S := by
  have h := closure_minimal ((P.rim_inside he).trans inter_subset_left) (body_closed S)
  exact ⟨h (M.edge e).endpoints.1,h (M.edge e).endpoints.2⟩

theorem rim_at (ha : Admissible A) {x : Plane} (hx : x ∈ interior square)
    (hv : x ∉ M.exceptional) (hs : x ∈ body S) (ht : x ∈ body Sᶜ) :
    ∃ e ∈ P.rim S, x ∈ (M.edge e).segment := by
  obtain ⟨c,hc,hxc⟩ := body_mem.mp hs
  obtain ⟨d,hd,hxd⟩ := body_mem.mp ht
  have hn : c ≠ d := fun h => Finset.mem_compl.mp hd (h ▸ hc)
  obtain ⟨e,he,hxe⟩ := side_at ha hx hv hn hxc hxd
  obtain ⟨f,hf,hxf⟩ := side_at ha hx hv hn.symm hxd hxc
  have hne : e ≠ f := fun h => hn (he.symm.trans ((congrArg Sigma.fst h).trans hf))
  have hp := P.unique e f hne (M.shared_point hxe hxf)
  exact ⟨e,P.rim_mem.mpr (by rw [he,hp,hf]; exact ⟨hc,Finset.mem_compl.mp hd⟩),hxe⟩

end FourEqualAreas.EdgeMesh.Pairing
