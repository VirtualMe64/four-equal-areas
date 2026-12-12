import FourEqualAreas.MergeCost

/-! If two closed sets cover the open square and each contains an open
piece, their intersection inside the square cannot be finite. Choose a
vertical and horizontal line avoiding the exceptional points. -/

noncomputable section
open Set
namespace FourEqualAreas

theorem coord_open (i : Fin 2) : IsOpenMap (fun z : Plane => z i) := by
  let f := EuclideanSpace.proj (𝕜 := ℝ) i
  have hs : Function.Surjective f := by
    intro x
    exact ⟨pt x x, by change pt x x i = x; fin_cases i <;> simp⟩
  exact f.isOpenMap hs

theorem avoid_coordinate (i : Fin 2) {S V : Set Plane} (ho : IsOpen S) (hn : S.Nonempty)
    (hv : V.Finite) : ∃ x ∈ S, x i ∉ (fun z : Plane => z i) '' V := by
  obtain ⟨a,b,hab,hs⟩ := (coord_open i S ho).exists_Ioo_subset (hn.image _)
  obtain ⟨t,ht,h⟩ := (Ioo_infinite hab).exists_notMem_finite (hv.image (fun z => z i))
  obtain ⟨x,hx,rfl⟩ := hs ht
  exact ⟨x,hx,h⟩

theorem mixed_inside {x y : Plane} (hx : x ∈ interior square) (hy : y ∈ interior square) :
    pt (x 0) (y 1) ∈ interior square := by
  let s (i : Fin 2) := (fun z : Plane => z i) '' interior square
  have ho (i : Fin 2) : IsOpen (s i) := coord_open i _ isOpen_interior
  have hc (i : Fin 2) : Continuous (fun z : Plane => z i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i
  have h (i : Fin 2) : s i ⊆ Icc 0 1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact interior_subset hz i
  have hu := ((ho 0).preimage (hc 0)).inter ((ho 1).preimage (hc 1))
  refine interior_maximal ?_ hu ⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩
  exact fun z hz => (square_iff z).mpr ⟨h 0 hz.1,h 1 hz.2⟩

theorem square_contact {S T U V W : Set Plane} (hs : IsClosed S) (ht : IsClosed T)
    (h : interior square ⊆ S ∪ T)
    (hu : IsOpen U) (hu' : U.Nonempty) (hus : U ⊆ interior square ∩ S)
    (hv : IsOpen V) (hv' : V.Nonempty) (hvt : V ⊆ interior square ∩ T)
    (hw : W.Finite) : ∃ z ∈ interior square, z ∈ S ∧ z ∈ T ∧ z ∉ W := by
  obtain ⟨x,hx,hx'⟩ := avoid_coordinate 0 hu hu' hw
  obtain ⟨y,hy,hy'⟩ := avoid_coordinate 1 hv hv' hw
  let B (i : Fin 2) (a : ℝ) := interior square ∩ {z : Plane | z i = a}
  have hb (i : Fin 2) (a : ℝ) : IsPreconnected (B i a) :=
    (convex_square.interior.inter (convex_hyperplane
      (show IsLinearMap ℝ (fun z : Plane => z i) from (EuclideanSpace.proj (𝕜 := ℝ) i).isLinear) a)).isPreconnected
  let p := pt (x 0) (y 1)
  have hp : p ∈ interior square := mixed_inside (hus hx).1 (hvt hy).1
  rcases h hp with hp' | hp'
  · obtain ⟨z,⟨hz,he⟩,hzs,hzt⟩ := isPreconnected_closed_iff.mp (hb 1 (y 1)) S T hs ht
      (inter_subset_left.trans h) ⟨p,⟨hp,rfl⟩,hp'⟩ ⟨y,⟨(hvt hy).1,rfl⟩,(hvt hy).2⟩
    exact ⟨z,hz,hzs,hzt,fun hw' => hy' ⟨z,hw',he⟩⟩
  · obtain ⟨z,⟨hz,he⟩,hzs,hzt⟩ := isPreconnected_closed_iff.mp (hb 0 (x 0)) S T hs ht
      (inter_subset_left.trans h) ⟨x,⟨(hus hx).1,rfl⟩,(hus hx).2⟩ ⟨p,⟨hp,rfl⟩,hp'⟩
    exact ⟨z,hz,hzs,hzt,fun hw' => hx' ⟨z,hw',he⟩⟩

end FourEqualAreas
