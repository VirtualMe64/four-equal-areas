import FourEqualAreas.GapContact

/-! A gap between the reaches of two opposite cells forces at least that
much shared length between the other two. The edges are counted in both
directions in the network. -/

noncomputable section
open Set MeasureTheory Real
namespace FourEqualAreas
open Lower

theorem Lower.Network.remaining_pair (N : Network) {a i d j : Idx}
    (hia : i ≠ a) (hid : i ≠ d) (hja : j ≠ a) (hjd : j ≠ d) (hij : i ≠ j) :
    2 * N.link i j ≤ N.remaining a d := by
  let U := (Finset.univ.erase a).erase d
  have hi : i ∈ U := by simp [U,hia,hid]
  have hj : j ∈ U := by simp [U,hja,hjd]
  let f (k : Idx) := ∑ l ∈ U, N.link k l
  have hsub : ({i,j} : Finset Idx) ⊆ U := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have h : (∑ k ∈ ({i,j} : Finset Idx), f k) ≤ N.remaining a d :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
      Finset.sum_nonneg fun l _ => N.nonneg k l
  rw [Finset.sum_pair hij] at h
  have h₁ : N.link i j ≤ f i := Finset.single_le_sum (fun l _ => N.nonneg i l) hj
  have h₂ : N.link j i ≤ f j := Finset.single_le_sum (fun l _ => N.nonneg j l) hi
  linarith only [h,h₁,h₂,N.symm i j]

namespace EdgeMesh.Pairing
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D} (P : M.Pairing)

theorem gap_link (ha : Admissible A) {b : Bool} {a i d j : Idx}
    (hs : SideOrder P.tags b a i d j) (hne : i ≠ j)
    (hall : ∀ k : Idx, k = a ∨ k = i ∨ k = d ∨ k = j)
    {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (ha' : ∀ z ∈ square, a ∈ P.tags z → Diagonal.height b z ≤ l)
    (hd' : ∀ z ∈ square, d ∈ P.tags z → √2 - Diagonal.height b z ≤ r) :
    √2 - r - l ≤ P.network.link i j := by
  have hsub : Ioo l (√2-r) ⊆ Diagonal.height b '' P.interfaceSet i j := by
    intro t ht
    refine P.slice_contact ha hs hne (hl.trans_lt ht.1)
      (ht.2.trans_le (sub_le_self _ hr)) ?_
    rintro x ⟨hx,he⟩
    have h₁ : a ∉ P.tags x := by
      intro h
      exact ht.1.not_ge (he ▸ ha' x hx h)
    have h₂ : d ∉ P.tags x := by
      intro h
      linarith only [hd' x hx h,he,ht.2]
    refine ⟨?_,h₁,h₂⟩
    intro k hk
    rcases hall k with h | h | h | h
    · exact False.elim (h₁ (h ▸ hk))
    · exact Or.inl h
    · exact False.elim (h₂ (h ▸ hk))
    · exact Or.inr h
  have hu := (measure_mono (μ := volume) hsub).trans (P.projected_link ha (Diagonal.short b) hne)
  rw [Real.volume_Ioo] at hu
  exact (ENNReal.ofReal_le_ofReal_iff (P.network.nonneg i j)).mp hu

/-- The geometric certificates required at an opposite pair now refer
only to its two corner paths and their maximum projections. -/
structure Caps (b : Bool) (a d : Idx) where
  left : CornerPaths (D a).color.a (P.network.p a)
  right : CornerPaths (D d).color.a (P.network.p d)
  near : ∀ z ∈ square, a ∈ P.tags z → Diagonal.height b z ≤ Corner.reach left.P
  far : ∀ z ∈ square, d ∈ P.tags z → √2 - Diagonal.height b z ≤ Corner.reach right.P

theorem gap_bound (ha : Admissible A) {b : Bool} {a i d j : Idx}
    (hs : SideOrder P.tags b a i d j) (C : P.Caps b a d)
    (hall : ∀ k : Idx, k = a ∨ k = i ∨ k = d ∨ k = j)
    (hia : i ≠ a) (hid : i ≠ d) (hja : j ≠ a) (hjd : j ≠ d) (hij : i ≠ j) :
    2 * (√2 - Corner.reach C.right.P - Corner.reach C.left.P) ≤ P.network.remaining a d := by
  have hc : 0 ≤ c := by unfold c; positivity
  have h := P.gap_link ha hs hij hall (mul_nonneg hc C.left.meet.positive.le)
    (mul_nonneg hc C.right.meet.positive.le) C.near C.far
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans
    (P.network.remaining_pair hia hid hja hjd hij)

end EdgeMesh.Pairing
end FourEqualAreas
