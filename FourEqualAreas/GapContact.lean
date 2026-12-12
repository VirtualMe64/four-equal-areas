import FourEqualAreas.DiagonalSlice

/-! If the boundary labels are in cyclic order and two corner cells miss
a diagonal slice, then the other two cells meet in its interior. -/

noncomputable section
open Set MeasureTheory Real
namespace FourEqualAreas
open Lower Diagonal

/-- Express the side labels in either horizontal orientation. The labels
are in order from the lower left of the chosen frame. -/
structure SideOrder (tags : Plane → Set Idx) (b : Bool) (a i d j : Idx) : Prop where
  bottom : ∀ z ∈ square, z 1 = 0 → tags z ⊆ {a,i}
  right : ∀ z ∈ square, u b z = 1 → tags z ⊆ {i,d}
  top : ∀ z ∈ square, z 1 = 1 → tags z ⊆ {d,j}
  left : ∀ z ∈ square, u b z = 0 → tags z ⊆ {j,a}

namespace EdgeMesh.Pairing
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D} (P : M.Pairing)

theorem tags_closed (i : Idx) : IsClosed {z | i ∈ P.tags z} := by
  have he : {z | i ∈ P.tags z} = patchUnion {c | P.owner c = i} := by
    ext x
    constructor
    · rintro ⟨c,hc,h⟩
      exact mem_iUnion₂.mpr ⟨c,h,hc⟩
    · intro h
      obtain ⟨c,hc,h'⟩ := mem_iUnion₂.mp h
      exact ⟨c,h',hc⟩
  rw [he]
  exact patchUnion_closed _

theorem interface_of_tags {x : Plane} {i j : Idx} (hi : i ∈ P.tags x) (hj : j ∈ P.tags x)
    (hx : x ∈ interior square) : x ∈ P.interfaceSet i j := by
  obtain ⟨c,hc,he⟩ := hi
  obtain ⟨d,hd,hf⟩ := hj
  exact mem_iUnion₂.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,
    mem_iUnion₂.mpr ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩,hx,hc,hd⟩⟩

theorem slice_contact (ha : Admissible A) {b : Bool} {a i d j : Idx}
    (hs : SideOrder P.tags b a i d j) (hne : i ≠ j) {t : ℝ} (ht : 0 < t) (ht' : t < √2)
    (h : ∀ x ∈ level b t, P.tags x ⊆ {i,j} ∧ a ∉ P.tags x ∧ d ∉ P.tags x) :
    t ∈ Diagonal.height b '' P.interfaceSet i j := by
  have hi (x : Plane) (hx : x ∈ level b t) (he : x 1 = 0 ∨ u b x = 1) :
      P.tags x ⊆ {i} := by
    intro k hk
    rcases he with he | he
    · rcases hs.bottom x hx.1 he hk with rfl | hki
      · exact False.elim ((h x hx).2.1 hk)
      · exact hki
    · rcases hs.right x hx.1 he hk with hki | hkd
      · exact hki
      · exact False.elim ((h x hx).2.2 (mem_singleton_iff.mp hkd ▸ hk))
  have hj (x : Plane) (hx : x ∈ level b t) (he : u b x = 0 ∨ x 1 = 1) :
      P.tags x ⊆ {j} := by
    intro k hk
    rcases he with he | he
    · rcases hs.left x hx.1 he hk with hkj | hka
      · exact hkj
      · exact False.elim ((h x hx).2.1 (mem_singleton_iff.mp hka ▸ hk))
    · rcases hs.top x hx.1 he hk with hkd | hkj
      · exact False.elim ((h x hx).2.2 (hkd ▸ hk))
      · exact hkj
  obtain ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩ := endpoints b ht ht'
  have hm (z : Plane) (hz : z ∈ level b t) (k : Idx) (hk : P.tags z ⊆ {k}) :
      k ∈ P.tags z := by
    obtain ⟨l,hl⟩ := P.tags_nonempty ha hz.1
    exact (mem_singleton_iff.mp (hk hl)) ▸ hl
  have hcov : level b t ⊆ {z | i ∈ P.tags z} ∪ {z | j ∈ P.tags z} := by
    intro z hz
    obtain ⟨k,hk⟩ := P.tags_nonempty ha hz.1
    rcases (h z hz).1 hk with he | he
    · exact Or.inl (show i ∈ P.tags z from he ▸ hk)
    · exact Or.inr (show j ∈ P.tags z from mem_singleton_iff.mp he ▸ hk)
  obtain ⟨z,hz,hzi,hzj⟩ := isPreconnected_closed_iff.mp (Diagonal.connected b t) _ _
    (P.tags_closed i) (P.tags_closed j) hcov ⟨x,hx,hm x hx i (hi x hx ex)⟩
      ⟨y,hy,hm y hy j (hj y hy ey)⟩
  have h₁ : ¬(z 1 = 0 ∨ u b z = 1) := fun he => hne (mem_singleton_iff.mp (hi z hz he hzj)).symm
  have h₂ : ¬(u b z = 0 ∨ z 1 = 1) := fun he => hne (mem_singleton_iff.mp (hj z hz he hzi))
  have hu := u_bound b hz.1
  have hv := hz.1 1
  have hin := interior_of_strict (x := z) b
    ⟨hu.1.lt_of_ne (fun e => h₂ (Or.inl e.symm)),hu.2.lt_of_ne (fun e => h₁ (Or.inr e))⟩
    ⟨hv.1.lt_of_ne (fun e => h₁ (Or.inl e.symm)),hv.2.lt_of_ne (fun e => h₂ (Or.inr e))⟩
  exact ⟨z,P.interface_of_tags hzi hzj hin,hz.2⟩

end EdgeMesh.Pairing
end FourEqualAreas
