import FourEqualAreas.SharpSector

/-! The sharp corner bound applies to actual merged cells once the
one-corner conclusion and nonseparation have been obtained. -/
noncomputable section
open Set Real MeasureTheory
namespace FourEqualAreas
open Lower

theorem Frame.near_origin (b : Bool) : (Frame.mk b false).place 0 0 =
    if b then corner 1 else corner 0 := by
  cases b
  · rfl
  · change pt (1-0) 0 = pt 1 0
    rw [sub_zero]

theorem Frame.far_origin (b : Bool) : (Frame.mk (!b) true).place 0 0 =
    if b then corner 3 else corner 2 := by
  cases b
  · change pt (1-0) (1-0) = pt 1 1
    rw [sub_zero]
  · change pt 0 (1-0) = pt 0 1
    rw [sub_zero]

theorem Frame.far_X (b : Bool) (z : Plane) :
    (Frame.mk (!b) true).X z = 1 - Diagonal.u b z := by
  cases b <;> simp [Frame.X,Diagonal.u,Diagonal.flip]

theorem Frame.far_height (b : Bool) (z : Plane) :
    √2 - Diagonal.height b z =
    c * ((Frame.mk (!b) true).X z + (Frame.mk (!b) true).Y z) := by
  rw [far_X,Diagonal.height,c]
  change _ = √2 / 2 * (1-Diagonal.u b z + (1-z 1))
  ring

namespace EdgeMesh.Pairing
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D} (P : M.Pairing)

theorem corner_cost (ha : Admissible A) {r : Idx} {F : Frame} (H : F.Sector (P.members r)) :
    ∃ W : CornerCost (D r).color.a (P.network.p r),
      ∀ z, r ∈ P.tags z → c * (F.X z + F.Y z) ≤ W.reach := by
  obtain ⟨l,hl,hz,he⟩ := H.sharp P ha
  rw [P.member_cost] at he
  have hi : 2*√(v*(D r).color.a) ≤ P.network.p r - l :=
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (P.contains r) v_pos.le)) (by norm_num : (0:ℝ) ≤ 2)).trans he
  exact ⟨⟨l,hl,hi⟩,fun z h => hz z (P.member_iff.mpr h)⟩

theorem actual_caps (ha : Admissible A) {b : Bool} {a i d j : Idx}
    (hs : SideOrder P.tags b a i d j)
    (ha' : a ∈ P.tags (if b then corner 1 else corner 0))
    (hd' : d ∈ P.tags (if b then corner 3 else corner 2))
    (hai : a ≠ i) (had : a ≠ d) (haj : a ≠ j) (hdi : d ≠ i) (hdj : d ≠ j) :
    Nonempty (P.Caps b a d) := by
  have h₁ : (Frame.mk b false).Sector (P.members a) := by
    refine ⟨by rw [Frame.near_origin]; exact P.member_iff.mpr ha',P.member_connected ha _,?_⟩
    intro z hz
    have h := body_square _ hz
    have ht := P.member_iff.mp hz
    have hu := (Frame.mk b false).limits h
    refine ⟨hu.1.2.lt_of_ne ?_,hu.2.2.lt_of_ne ?_⟩
    · intro e
      exact (hs.right z h e ht).elim hai (fun g => had (mem_singleton_iff.mp g))
    · intro e
      exact (hs.top z h e ht).elim had (fun g => haj (mem_singleton_iff.mp g))
  have h₂ : (Frame.mk (!b) true).Sector (P.members d) := by
    refine ⟨by rw [Frame.far_origin]; exact P.member_iff.mpr hd',P.member_connected ha _,?_⟩
    intro z hz
    have h := body_square _ hz
    have ht := P.member_iff.mp hz
    have hu := (Frame.mk (!b) true).limits h
    refine ⟨hu.1.2.lt_of_ne ?_,hu.2.2.lt_of_ne ?_⟩
    · intro e
      rw [Frame.far_X] at e
      exact (hs.left z h (by linarith only [e]) ht).elim hdj (fun g => had.symm (mem_singleton_iff.mp g))
    · intro e
      change 1-z 1 = 1 at e
      exact (hs.bottom z h (by linarith only [e]) ht).elim had.symm (fun g => hdi (mem_singleton_iff.mp g))
  obtain ⟨W,hW⟩ := P.corner_cost ha h₁
  obtain ⟨V,hV⟩ := P.corner_cost ha h₂
  refine ⟨⟨W,V,fun z _ ht => hW z ht,fun z _ ht => ?_⟩⟩
  rw [Frame.far_height]
  exact hV z ht

theorem actual_opposite (ha : PolygonPartition A) (hn : ∀ i, ¬ P.network.separates i)
    (hc : ∀ i, P.count ha i = 1) :
    Nonempty (Opposite (fun k => (D k).color) P.network) := by
  have hs := P.ordered ha hn hc
  have he := (P.label_bijective ha hc).1
  apply P.caps_opposite ha hn hc
  · intro _
    exact P.actual_caps ha.admissible hs (P.at_corner ha 0) (P.at_corner ha 2)
      (he.ne (by decide)) (he.ne (by decide)) (he.ne (by decide))
      (he.ne (by decide)) (he.ne (by decide))
  · intro _
    exact P.actual_caps ha.admissible hs.reflect (P.at_corner ha 1) (P.at_corner ha 3)
      (he.ne (by decide)) (he.ne (by decide)) (he.ne (by decide))
      (he.ne (by decide)) (he.ne (by decide))

end EdgeMesh.Pairing
end FourEqualAreas
