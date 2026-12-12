import FourEqualAreas.RimExit

/-! If both lateral walls are missed, exits to the left and right are
distinct edges on every ordinary slice. -/
noncomputable section
open Set
namespace FourEqualAreas
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D}
  {S : Finset (Piece D)} {i j : Fin 2} {m : ℝ}

def Walls (S : Finset (Piece D)) (i : Fin 2) (m : ℝ) :=
  (m = 1 ∧ ∃ a, Miss S i a) ∨ (m = 2 ∧ Miss S i 0 ∧ Miss S i 1)

theorem Walls.mono (h : Walls S i m) {T : Finset (Piece D)} (ht : T ⊆ S) :
    Walls T i m := by
  rcases h with ⟨h,a,ha⟩|⟨h,ha,hb⟩
  · exact Or.inl ⟨h,a,ha.mono ht⟩
  · exact Or.inr ⟨h,ha.mono ht,hb.mono ht⟩

theorem StraightEdge.unique_level {L : StraightEdge} {x y : Plane}
    (hx : x ∈ L.segment) (hy : y ∈ L.segment) (he : x j = y j) (hn : x j ≠ L.src j) :
    x = y := by
  obtain ⟨s,_,hs⟩ := L.param hx
  obtain ⟨t,_,ht⟩ := L.param hy
  have hd : L.dst j - L.src j ≠ 0 := by
    intro h
    apply hn
    rw [hs j,Corner.line,h,mul_zero,add_zero]
  rw [hs j,ht j,Corner.line,Corner.line] at he
  have he' := mul_right_cancel₀ hd (add_left_cancel he)
  ext k
  rw [hs k,ht k,he']

namespace EdgeMesh.Pairing
variable (P : M.Pairing)

theorem rim_cover (ha : Admissible A) (hij : i ≠ j) (hw : Walls S i m) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ t ∈ (fun z : Plane => z j) '' body S, t ∉ E →
      Covered (P.rim S) m (fun e => t ∈ uIcc ((M.edge e).src j) ((M.edge e).dst j)) := by
  let E := (fun z : Plane => z j) '' M.exceptional
  let F := range fun e : M.Side => (M.edge e).src j
  refine ⟨critical D j ∪ E ∪ F,((critical_finite D j).union
    (M.exceptional_finite.image _)).union (finite_range _),?_⟩
  rintro _ ⟨z,hz,rfl⟩ hn
  obtain ⟨x,hx,he⟩ := body_generic (fun h => hn (Or.inl (Or.inl h))) hz rfl
  have hv : x j ∉ E := fun h => hn (Or.inl (Or.inr (he ▸ h)))
  rw [← he]
  rcases hw with ⟨rfl,a,ha'⟩|⟨rfl,h₀,h₁⟩
  · obtain ⟨e,he',y,hy,hy',_⟩ := P.rim_exit ha hij.symm ha' hx hv
    refine ⟨{e},Finset.singleton_subset_iff.mpr he',by simp,?_⟩
    intro f hf
    rw [Finset.mem_singleton.mp hf,← hy']
    exact (M.edge e).between hy j
  · obtain ⟨e,he',y,hy,hy',hyl,hyn⟩ := P.rim_exit ha hij.symm h₀ hx hv
    obtain ⟨f,hf',w,hw,hw',hwl,hwn⟩ := P.rim_exit ha hij.symm h₁ hx hv
    have hxi := body_square S (bulk_inside S hx).2 i
    rw [uIcc_of_ge hxi.1] at hyl
    rw [uIcc_of_le hxi.2] at hwl
    have hne : e ≠ f := by
      rintro rfl
      have hys : y j ≠ (M.edge e).src j := fun h =>
        hn (Or.inr ⟨e,h.symm.trans (hy'.trans he)⟩)
      have eq := StraightEdge.unique_level hy hw (hy'.trans hw'.symm) hys
      exact hyn (le_antisymm hyl.2 (by rw [eq]; exact hwl.1))
    refine ⟨{e,f},Finset.insert_subset he' (Finset.singleton_subset_iff.mpr hf'),by simp [hne],?_⟩
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl|h
    · rw [← hy']
      exact (M.edge g).between hy j
    · rw [Finset.mem_singleton.mp h,← hw']
      exact (M.edge f).between hw j

end EdgeMesh.Pairing
end FourEqualAreas
