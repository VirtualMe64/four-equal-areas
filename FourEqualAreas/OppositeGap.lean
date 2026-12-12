import FourEqualAreas.Across

/-! Derive the opposite-pair certificate. The only inputs in this case are
the two polygonal chains for each nonadjacent opposite pair, together with
their area, length and reach properties. -/

noncomputable section
open Set
namespace FourEqualAreas
open Lower

theorem SideOrder.reflect {tags : Plane → Set Idx} {a i d j : Idx}
    (h : SideOrder tags false a i d j) : SideOrder tags true i a j d := by
  constructor
  · intro z hz he
    rw [Set.pair_comm]
    exact h.bottom z hz he
  · intro z hz he
    change 1-z 0 = 1 at he
    rw [Set.pair_comm]
    exact h.left z hz (show z 0 = 0 by linarith only [he])
  · intro z hz he
    rw [Set.pair_comm]
    exact h.top z hz he
  · intro z hz he
    change 1-z 0 = 0 at he
    rw [Set.pair_comm]
    exact h.right z hz (show z 0 = 1 by linarith only [he])

namespace EdgeMesh.Pairing
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D} (P : M.Pairing)
  (ha : PolygonPartition A)

theorem caps_opposite (hn : ∀ k, ¬ P.network.separates k) (hc : ∀ k, P.count ha k = 1)
    (h₀ : P.network.link (P.label ha 0) (P.label ha 2) = 0 →
      Nonempty (P.Caps false (P.label ha 0) (P.label ha 2)))
    (h₁ : P.network.link (P.label ha 1) (P.label ha 3) = 0 →
      Nonempty (P.Caps true (P.label ha 1) (P.label ha 3))) :
    Nonempty (Opposite (fun k => (D k).color) P.network) := by
  have he := P.label_bijective ha hc
  have hs := P.ordered ha hn hc
  rcases P.opposite_absent ha hc with h | h
  · obtain ⟨C⟩ := h₀ h
    refine ⟨⟨P.label ha 0,P.label ha 2,he.1.ne (by decide),h,C.left,C.right,?_⟩⟩
    apply P.gap_bound ha.admissible hs C
    · intro k
      obtain ⟨t,rfl⟩ := he.2 k
      fin_cases t <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))
    all_goals exact he.1.ne (by decide)
  · obtain ⟨C⟩ := h₁ h
    refine ⟨⟨P.label ha 1,P.label ha 3,he.1.ne (by decide),h,C.left,C.right,?_⟩⟩
    apply P.gap_bound ha.admissible hs.reflect C
    · intro k
      obtain ⟨t,rfl⟩ := he.2 k
      fin_cases t <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))
    all_goals exact he.1.ne (by decide)

end EdgeMesh.Pairing
end FourEqualAreas
