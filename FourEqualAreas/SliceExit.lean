import FourEqualAreas.OppositeGap

/-! On a coordinate slice, a point of a single label and a point missing
that label force an interior contact, even if the endpoints lie on the rim. -/

noncomputable section
open Set MeasureTheory
namespace FourEqualAreas
open Lower

theorem axis_interior {k l : Fin 2} (hne : k ≠ l) {x y z : Plane}
    {t : ℝ} (ht : t ∈ Ioo 0 1) (hx : x ∈ square) (hy : y ∈ square)
    (hx' : x k = t) (hy' : y k = t) (hz : z k = t)
    (hb : z l ∈ uIcc (x l) (y l)) (hnx : z ≠ x) (hny : z ≠ y) : z ∈ interior square := by
  have h₁ : z l ≠ x l := by
    intro h
    apply hnx
    ext i
    rcases (show i = k ∨ i = l by omega) with rfl | rfl
    · exact hz.trans hx'.symm
    · exact h
  have h₂ : z l ≠ y l := by
    intro h
    apply hny
    ext i
    rcases (show i = k ∨ i = l by omega) with rfl | rfl
    · exact hz.trans hy'.symm
    · exact h
  have hv (i : Fin 2) : z i ∈ Ioo 0 1 := by
    rcases (show i = k ∨ i = l by omega) with rfl | rfl
    · rwa [hz]
    rcases mem_uIcc.mp hb with h | h
    · exact ⟨(hx _).1.trans_lt (h.1.lt_of_ne h₁.symm),(h.2.lt_of_ne h₂).trans_le (hy _).2⟩
    · exact ⟨(hy _).1.trans_lt (h.1.lt_of_ne h₂.symm),(h.2.lt_of_ne h₁).trans_le (hx _).2⟩
  exact Diagonal.interior_of_strict false (hv 0) (hv 1)

namespace EdgeMesh.Pairing
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D} (P : M.Pairing)

theorem slice_exit (ha : Admissible A) {k l : Fin 2} (hne : k ≠ l) {i : Idx} {x y : Plane}
    {t : ℝ} (ht : t ∈ Ioo 0 1) (hx : x ∈ carrier P.tags {i}) (hy : y ∈ square)
    (hx' : x k = t) (hy' : y k = t) (hn : i ∉ P.tags y) :
    ∃ j, j ≠ i ∧ t ∈ (fun z : Plane => z k) '' P.interfaceSet i j := by
  let S := {z : Plane | z k = t} ∩ {z : Plane | z l ∈ uIcc (x l) (y l)}
  let T := ⋃ j ∈ ({i}ᶜ : Set Idx), {z | j ∈ P.tags z}
  have hs : Convex ℝ S :=
    (convex_hyperplane (EuclideanSpace.proj (𝕜 := ℝ) k).isLinear t).inter
      ((convex_Icc _ _).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) l).toLinearMap)
  have hT : IsClosed T := (Set.toFinite _).isClosed_biUnion fun j _ => P.tags_closed j
  have hcov : S ⊆ {z | i ∈ P.tags z} ∪ T := by
    rintro z ⟨hz,hb⟩
    by_cases h : z = x
    · subst z
      obtain ⟨j,hj⟩ := hx.2.1
      exact Or.inl (show i ∈ P.tags x from mem_singleton_iff.mp (hx.2.2 hj) ▸ hj)
    have hi : z ∈ square := by
      by_cases h' : z = y
      · exact h'.symm ▸ hy
      exact interior_subset (axis_interior hne ht hx.1 hy hx' hy' hz hb h h')
    obtain ⟨j,hj⟩ := P.tags_nonempty ha hi
    by_cases hj' : j = i
    · exact Or.inl (show i ∈ P.tags z from hj' ▸ hj)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j,hj',hj⟩)
  obtain ⟨a,ha'⟩ := hx.2.1
  have hi : i ∈ P.tags x := mem_singleton_iff.mp (hx.2.2 ha') ▸ ha'
  obtain ⟨b,hb⟩ := P.tags_nonempty ha hy
  have hyT : y ∈ T := mem_iUnion₂.mpr ⟨b,show b ≠ i from fun e => hn (e ▸ hb),hb⟩
  obtain ⟨z,⟨hz,hb'⟩,hzi,hzT⟩ := isPreconnected_closed_iff.mp hs.isPreconnected _ _
    (P.tags_closed i) hT hcov ⟨x,⟨hx',left_mem_uIcc⟩,hi⟩ ⟨y,⟨hy',right_mem_uIcc⟩,hyT⟩
  obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.mp hzT
  have hnx : z ≠ x := by rintro rfl; exact hj (hx.2.2 hzj)
  have hny : z ≠ y := by rintro rfl; exact hn hzi
  have hin := axis_interior hne ht hx.1 hy hx' hy' hz hb' hnx hny
  exact ⟨j,hj,z,P.interface_of_tags hzi hzj hin,hz⟩

end EdgeMesh.Pairing
end FourEqualAreas
