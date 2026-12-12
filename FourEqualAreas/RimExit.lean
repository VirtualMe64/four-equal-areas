import FourEqualAreas.PatchRim
import FourEqualAreas.Collar

/-! A ray from an open component to a missing wall crosses a measured
edge, except on the finite set of levels through mesh vertices. -/
noncomputable section
open Set
namespace FourEqualAreas
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D}
  {S : Finset (Piece D)} {i j : Fin 2} {a b : ℝ}

def Miss (S : Finset (Piece D)) (i : Fin 2) (a : ℝ) :=
  (a = 0 ∨ a = 1) ∧ ∀ x ∈ body S, x i ≠ a

theorem Miss.mono (h : Miss S i a) {T : Finset (Piece D)} (ht : T ⊆ S) :
    Miss T i a := ⟨h.1,fun x hx => h.2 x (body_mono ht hx)⟩

theorem assemble_coords (h : i ≠ j) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    ∃ z ∈ square, z i = u ∧ z j = v := by
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact ⟨pt u v,(square_iff _).mpr ⟨hu,hv⟩,rfl,rfl⟩
  · exact ⟨pt v u,(square_iff _).mpr ⟨hv,hu⟩,rfl,rfl⟩
  · exact (h rfl).elim

namespace EdgeMesh.Pairing
variable (P : M.Pairing)

theorem rim_exit (ha : Admissible A) (hij : i ≠ j) (hm : Miss S j b)
    {x : Plane} (hx : x ∈ bulk S) (hv : x i ∉ (fun z : Plane => z i) '' M.exceptional) :
    ∃ e ∈ P.rim S, ∃ z ∈ (M.edge e).segment, z i = x i ∧ z j ∈ uIcc (x j) b ∧ z j ≠ x j := by
  have ht := inside_coords (bulk_inside S hx).1 i
  have hb : b ∈ Icc (0:ℝ) 1 := by rcases hm.1 with rfl|rfl <;> simp
  obtain ⟨y,hy,hy',hy''⟩ := assemble_coords hij (Ioo_subset_Icc_self ht) hb
  have hny : y ∉ body S := fun h => hm.2 y h hy''
  let V := {z : Plane | z i = x i} ∩ {z : Plane | z j ∈ uIcc (x j) b}
  have hc : Convex ℝ V :=
    (convex_hyperplane (EuclideanSpace.proj (𝕜 := ℝ) i).isLinear (x i)).inter
      ((convex_Icc _ _).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) j).toLinearMap)
  have hs : V ⊆ square := by
    intro z hz k
    rcases (show k = i ∨ k = j by omega) with rfl|rfl
    · rw [hz.1]
      exact Ioo_subset_Icc_self ht
    · exact ordConnected_Icc.uIcc_subset (body_square S (bulk_inside S hx).2 _) hb hz.2
  have hyc := (body_cover ha S hy).resolve_left hny
  obtain ⟨z,⟨he,hz⟩,h₁,h₂⟩ := isPreconnected_closed_iff.mp hc.isPreconnected _ _
    (body_closed S) (body_closed Sᶜ) (hs.trans (body_cover ha S))
    ⟨x,⟨rfl,left_mem_uIcc⟩,(bulk_inside S hx).2⟩
    ⟨y,⟨hy',hy''.symm ▸ right_mem_uIcc⟩,hyc⟩
  have hnx : z ≠ x := by rintro rfl; exact bulk_away ha hx h₂
  have hny' : z ≠ y := by rintro rfl; exact hny h₁
  have hi := axis_interior hij ht (body_square S (bulk_inside S hx).2) hy rfl hy' he
    (by rw [hy'']; exact hz) hnx hny'
  obtain ⟨e,he',he''⟩ := P.rim_at ha hi (fun h => hv ⟨z,h,he⟩) h₁ h₂
  refine ⟨e,he',z,he'',he,hz,fun h => hnx ?_⟩
  ext k
  rcases (show k = i ∨ k = j by omega) with rfl|rfl
  · exact he
  · exact h

end EdgeMesh.Pairing
end FourEqualAreas
