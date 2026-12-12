import FourEqualAreas.LocalFaces

/-! Two distinct components of the same color can have only finitely many
common closure points inside the square. In particular they cannot share a
positive-length interior edge. -/

noncomputable section
open Real Set MeasureTheory Metric

namespace FourEqualAreas

namespace Arrangement

theorem Line.open_form {L : Line} (hp : L.proper) : IsOpenMap L.form := by
  let g := LinearMap.toContinuousLinearMap (IsLinearMap.mk' L.form L.linear)
  have h : Function.Surjective g := by
    intro x
    rcases hp with ha | hb
    · refine ⟨pt (x/L.a) 0,?_⟩
      change L.form _ = x
      simp [Line.form, mul_div_cancel₀ _ ha]
    · refine ⟨pt 0 (x/L.b),?_⟩
      change L.form _ = x
      simp [Line.form, mul_div_cancel₀ _ hb]
  exact g.isOpenMap h

theorem strict_below {S : Set Plane} {L : Line} (hp : L.proper) (ho : IsOpen S)
    (h : ∀ x ∈ S, L.form x ≤ L.d) : S ⊆ below L := by
  have hs : L.form '' S ⊆ Iic L.d := by
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  have hi := interior_maximal hs (L.open_form hp _ ho)
  rw [interior_Iic] at hi
  exact fun x hx => hi ⟨x,hx,rfl⟩

theorem strict_above {S : Set Plane} {L : Line} (hp : L.proper) (ho : IsOpen S)
    (h : ∀ x ∈ S, L.d ≤ L.form x) : S ⊆ above L := by
  have hs : L.form '' S ⊆ Ici L.d := by
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  have hi := interior_maximal hs (L.open_form hp _ ho)
  rw [interior_Ici] at hi
  exact fun x hx => hi ⟨x,hx,rfl⟩

theorem local_shape {U B : Set Plane} {L : Line} (hp : L.proper)
    (hu : IsOpen U) (hr : interior (closure U) = U) (ho : IsOpen B)
    (hl : uniform (B ∩ below L) U) (hh : uniform (B ∩ above L) U) :
    B ∩ U = B ∨ B ∩ U = B ∩ below L ∨ B ∩ U = B ∩ above L ∨ B ∩ U = ∅ := by
  rcases hl with hl | hl <;> rcases hh with hh | hh
  · have hs : B ⊆ closure U := by
      intro x hx
      by_contra hn
      have h : B ∩ (closure U)ᶜ ⊆ below L :=
        strict_below hp (ho.inter isClosed_closure.isOpen_compl) fun _ hz =>
          le_of_not_gt fun h' => hz.2 (subset_closure (hh ⟨hz.1,h'⟩))
      exact hn (subset_closure (hl ⟨hx,h ⟨hx,hn⟩⟩))
    have he := interior_maximal hs ho
    rw [hr] at he
    exact Or.inl (inter_eq_self_of_subset_left he)
  · have hs : B ∩ U ⊆ below L := strict_below hp (ho.inter hu)
      fun _ hz => le_of_not_gt fun h' => disjoint_left.mp hh ⟨hz.1,h'⟩ hz.2
    have he : B ∩ U = B ∩ below L :=
      Subset.antisymm (subset_inter inter_subset_left hs) (subset_inter inter_subset_left hl)
    exact Or.inr (Or.inl he)
  · have hs : B ∩ U ⊆ above L := strict_above hp (ho.inter hu)
      fun _ hz => le_of_not_gt fun h' => disjoint_left.mp hl ⟨hz.1,h'⟩ hz.2
    have he : B ∩ U = B ∩ above L :=
      Subset.antisymm (subset_inter inter_subset_left hs) (subset_inter inter_subset_left hh)
    exact Or.inr (Or.inr (Or.inl he))
  · have hs : B ∩ U ⊆ below L := strict_below hp (ho.inter hu)
      fun _ hz => le_of_not_gt fun h' => disjoint_left.mp hh ⟨hz.1,h'⟩ hz.2
    have he : B ∩ U = ∅ :=
      eq_empty_of_forall_notMem fun _ h => disjoint_left.mp hl ⟨h.1,hs h⟩ h.2
    exact Or.inr (Or.inr (Or.inr he))

theorem local_convex {U B : Set Plane} {L : Line} (hp : L.proper)
    (hu : IsOpen U) (hr : interior (closure U) = U) (ho : IsOpen B) (hb : Convex ℝ B)
    (hl : uniform (B ∩ below L) U) (hh : uniform (B ∩ above L) U) :
    Convex ℝ (B ∩ U) := by
  rcases local_shape hp hu hr ho hl hh with he | he | he | he <;> rw [he]
  · exact hb
  · exact hb.inter (convex_halfSpace_lt L.linear _)
  · exact hb.inter (convex_halfSpace_gt L.linear _)
  · exact convex_empty

end Arrangement

namespace Division

variable {E : Set Plane} (D : Division E)

theorem preconnected_in_one {S : Set Plane} (h : IsPreconnected S)
    (hs : S ⊆ ⋃ i, D.part i) (j : Fin D.color.n) (hj : (S ∩ D.part j).Nonempty) :
    S ⊆ D.part j := by
  let V := ⋃ i, ⋃ _ : i ≠ j, D.part i
  have ho : IsOpen V := isOpen_iUnion fun i => isOpen_iUnion fun _ => D.opened i
  have hd : Disjoint (D.part j) V :=
    disjoint_iUnion_right.mpr fun i => disjoint_iUnion_right.mpr fun hn => D.disjoint hn.symm
  refine h.subset_left_of_subset_union (D.opened j) ho hd ?_ hj
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hz)
  by_cases hn : i = j
  · exact Or.inl (hn ▸ hi)
  · exact Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hn,hi⟩⟩)

theorem finite_contacts {A : Cells} (ha : polygonal A) {i : Fin 4}
    (D : Division (A i)) {j k : Fin D.color.n} (hne : j ≠ k) :
    (interior square ∩ (closure (D.part j) ∩ closure (D.part k))).Finite := by
  have hu := isOpen_iUnion D.opened
  obtain ⟨V,hv,h⟩ := Arrangement.local_faces ha i hu D.regular D.cover
  apply hv.subset
  rintro x ⟨hx,hj,hk⟩
  by_contra hn
  obtain ⟨L,r,hp,hr,hl,hh⟩ := h x hx hn
  have hc := Arrangement.local_convex hp hu D.regular isOpen_ball (convex_ball x r) hl hh
  have he (m : Fin D.color.n) (hm : x ∈ closure (D.part m)) :
      ((ball x r ∩ ⋃ i, D.part i) ∩ D.part m).Nonempty := by
    obtain ⟨y,hy,hym⟩ := mem_closure_iff.mp hm _ isOpen_ball (mem_ball_self hr)
    exact ⟨y,⟨hy,mem_iUnion.mpr ⟨m,hym⟩⟩,hym⟩
  have hs := D.preconnected_in_one hc.isPreconnected inter_subset_right j (he j hj)
  obtain ⟨z,hz,hz'⟩ := he k hk
  exact disjoint_left.mp (D.disjoint hne) (hs hz) hz'

end Division
end FourEqualAreas
