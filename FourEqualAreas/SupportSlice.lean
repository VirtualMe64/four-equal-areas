import FourEqualAreas.Oblique

/-! Oblique sections of a region containing the origin and missing the
far walls. Beyond the two axis intercepts, both ends of a section have
to exit through a measured edge. -/
noncomputable section
open Set Real
namespace FourEqualAreas.Frame
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D}
  {S : Finset (Piece D)} {F : Frame} {a b t : ℝ}

/-- The coordinate axes are the walls incident to the chosen corner. -/
structure Sector (F : Frame) (S : Finset (Piece D)) : Prop where
  origin : F.place 0 0 ∈ body S
  connected : IsPreconnected (body S)
  away : ∀ z ∈ body S, F.X z < 1 ∧ F.Y z < 1

def onLevel (F : Frame) (S : Finset (Piece D)) (a b t : ℝ) :=
  body S ∩ {z | F.dot a b z = t}

theorem level_compact : IsCompact (F.onLevel S a b t) :=
  (body_compact S).inter_right (isClosed_eq (F.dot_cont a b) continuous_const)

theorem level_max {f : Plane → ℝ} (hf : Continuous f) {x : Plane} (hx : x ∈ interior (body S))
    (he : F.dot a b x = t)
    (improve : ∀ z ∈ interior (body S), F.dot a b z = t →
      ∃ y ∈ F.onLevel S a b t, f z < f y) :
    ∃ z ∈ F.onLevel S a b t, z ∉ interior (body S) ∧ f x < f z := by
  obtain ⟨y,hy,hy'⟩ := improve x hx he
  obtain ⟨z,hz,h⟩ := level_compact.exists_isMaxOn ⟨y,hy⟩ hf.continuousOn
  refine ⟨z,hz,?_,hy'.trans_le (h hy)⟩
  intro hi
  obtain ⟨w,hw,hw'⟩ := improve z hi hz.2
  exact hw'.not_ge (h hw)

theorem max_X {x : Plane} (hx : x ∈ interior (body S)) (he : F.dot a b x = t) (hb : b ≠ 0) :
    ∃ z ∈ F.onLevel S a b t, z ∉ interior (body S) ∧ F.X x < F.X z := by
  apply level_max F.X_cont hx he
  intro z hz he'
  obtain ⟨u,hu,hw⟩ := F.move hz (a/b) 1
  refine ⟨_,⟨hw,?_⟩,?_⟩
  · change F.dot a b _ = t
    rw [← he',dot,X_place,Y_place,dot]
    field_simp
    ring
  · simp [hu]

theorem max_Y {x : Plane} (hx : x ∈ interior (body S)) (he : F.dot a b x = t) (ha : a ≠ 0) :
    ∃ z ∈ F.onLevel S a b t, z ∉ interior (body S) ∧ F.Y x < F.Y z := by
  apply level_max F.Y_cont hx he
  intro z hz he'
  obtain ⟨u,hu,hw⟩ := F.move hz (-1) (-(b/a))
  refine ⟨_,⟨hw,?_⟩,?_⟩
  · change F.dot a b _ = t
    rw [← he',dot,X_place,Y_place,dot]
    field_simp
    ring
  · simp [hu]

namespace Sector
variable (H : Sector F S)

include H in
theorem intercepts :
    ∃ p ∈ body S, ∃ q ∈ body S, F.Y p = 0 ∧ F.X q = 0 ∧
      (∀ z ∈ body S, F.Y z = 0 → F.X z ≤ F.X p) ∧
      (∀ z ∈ body S, F.X z = 0 → F.Y z ≤ F.Y q) := by
  obtain ⟨p,⟨hp,hp'⟩,hp''⟩ :=
    ((body_compact S).inter_right (isClosed_eq F.Y_cont (continuous_const (y := (0:ℝ))))).exists_isMaxOn
      ⟨_,H.origin,F.Y_place _ _⟩ F.X_cont.continuousOn
  obtain ⟨q,⟨hq,hq'⟩,hq''⟩ :=
    ((body_compact S).inter_right (isClosed_eq F.X_cont (continuous_const (y := (0:ℝ))))).exists_isMaxOn
      ⟨_,H.origin,F.X_place _ _⟩ F.Y_cont.continuousOn
  exact ⟨p,hp,q,hq,hp',hq',fun _ h g => hp'' ⟨h,g⟩,fun _ h g => hq'' ⟨h,g⟩⟩

include H in
theorem hit (P : M.Pairing) (ha : Admissible A) (ht : t ∉ F.bad M a b)
    {z : Plane} (hz : z ∈ F.onLevel S a b t) (ho : z ∉ interior (body S))
    (hx : 0 < F.X z) (hy : 0 < F.Y z) :
    ∃ e ∈ P.rim S, z ∈ (M.edge e).segment :=
  P.rim_out ha hz.1 (F.inside ⟨hx,(H.away z hz.1).1⟩ ⟨hy,(H.away z hz.1).2⟩) ho
    (fun he => ht (Or.inl (Or.inr ⟨z,he,hz.2⟩)))

end Sector
end FourEqualAreas.Frame
