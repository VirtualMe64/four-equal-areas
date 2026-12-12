import FourEqualAreas.TwoIntervals

/-! Combine projections onto two reflected directions. The runs lost
along the two exterior walls in one projection are recovered in the
other projection. No ordering of the measured edges is required. -/
noncomputable section
open Set Real
namespace FourEqualAreas.Frame
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D}
  {S : Finset (Piece D)} {F : Frame} {a b : ℝ}

def width (F : Frame) (P : M.Pairing) (S : Finset (Piece D)) (a b : ℝ) :=
  ∑ e ∈ P.rim S, |F.dot a b (M.edge e).dst - F.dot a b (M.edge e).src|

namespace Sector
variable (H : Sector F S) (P : M.Pairing) (ha : Admissible A)
include H ha

theorem mixed_width (hu : 0 < a) (hv : 0 < b)
    {p q : Plane} (hp : p ∈ body S) (hq : q ∈ body S) (hp' : F.Y p = 0) (hq' : F.X q = 0) :
    a*F.X p + b*F.Y q ≤ F.width P S a (-b) := by
  have he : a*F.X p + b*F.Y q = 1 * (F.dot a (-b) p - F.dot a (-b) q) := by
    rw [dot,dot,hp',hq']; ring
  rw [he,width]
  apply multiplicity _ _ _ zero_le_one (F.bad_finite M a (-b))
  intro t ht hn
  obtain ⟨w,hw,he⟩ := H.connected.intermediate_value hq hp (F.dot_cont a (-b)).continuousOn ht
  obtain ⟨x,hx,hx'⟩ := generic_value (F.dot_cont a (-b))
    (fun h => hn (Or.inl (Or.inl h))) hw he
  obtain ⟨z,hz,ho,hl⟩ := max_X (bulk_interior S hx) hx' (neg_ne_zero.mpr hv.ne')
  obtain ⟨hx₀,hy₀⟩ := F.strict (bulk_inside S hx).1
  have hzy : 0 < F.Y z := by
    have eq : F.dot a (-b) z = F.dot a (-b) x := hz.2.trans hx'.symm
    unfold dot at eq
    apply pos_of_mul_pos_right _ hv.le
    nlinarith only [eq,mul_pos hu (sub_pos.mpr hl),mul_pos hv hy₀.1]
  obtain ⟨e,he,hze⟩ := H.hit P ha hn hz ho (hx₀.1.trans hl) hzy
  refine ⟨{e},Finset.singleton_subset_iff.mpr he,by simp,?_⟩
  intro g hg
  have eq : F.dot a (-b) z = t := hz.2
  rw [Finset.mem_singleton.mp hg,← eq]
  exact F.span hze

theorem positive_width (hu : 0 < a) (hv : 0 < b)
    {p q : Plane}
    (hp : ∀ z ∈ body S, F.Y z = 0 → F.X z ≤ F.X p)
    (hq : ∀ z ∈ body S, F.X z = 0 → F.Y z ≤ F.Y q)
    {w : Plane} (hw : w ∈ body S) :
    (F.dot a b w - a*F.X p) + (F.dot a b w - b*F.Y q) ≤ F.width P S a b := by
  apply two_intervals _ _ _ (F.bad_finite M a b)
  intro t ht hn hl
  have hn₀ : F.dot a b (F.place 0 0) ≤ t := by
    simp only [dot,X_place,Y_place,mul_zero,add_zero]
    rcases hl with h|h
    · have he := hp _ H.origin (F.Y_place 0 0)
      rw [X_place] at he
      exact (mul_nonneg hu.le he).trans h.le
    · have he := hq _ H.origin (F.X_place 0 0)
      rw [Y_place] at he
      exact (mul_nonneg hv.le he).trans h.le
  obtain ⟨u,hg,hg'⟩ := H.connected.intermediate_value H.origin hw (F.dot_cont a b).continuousOn
    (show t ∈ Icc _ _ from ⟨hn₀,ht⟩)
  obtain ⟨x,hx,hx'⟩ := generic_value (F.dot_cont a b)
    (fun h => hn (Or.inl (Or.inl h))) hg hg'
  obtain ⟨z,hz,hzo,hzx⟩ := max_X (bulk_interior S hx) hx' hv.ne'
  obtain ⟨y,hy,hyo,hyy⟩ := max_Y (bulk_interior S hx) hx' hu.ne'
  obtain ⟨hx₀,hy₀⟩ := F.strict (bulk_inside S hx).1
  have hz' : F.dot a b z = t := hz.2
  have hy' : F.dot a b y = t := hy.2
  have right (h : a*F.X p < t) : ∃ e ∈ P.rim S, z ∈ (M.edge e).segment := by
    refine H.hit P ha hn hz hzo (hx₀.1.trans hzx)
      (lt_of_le_of_ne (F.limits (body_square _ hz.1)).2.1 ?_)
    intro he
    rw [dot,← he,mul_zero,add_zero] at hz'
    exact h.not_ge (hz' ▸ mul_le_mul_of_nonneg_left (hp z hz.1 he.symm) hu.le)
  have top (h : b*F.Y q < t) : ∃ e ∈ P.rim S, y ∈ (M.edge e).segment := by
    refine H.hit P ha hn hy hyo ?_ (hy₀.1.trans hyy)
    refine lt_of_le_of_ne (F.limits (body_square _ hy.1)).1.1 ?_
    intro he
    rw [dot,← he,mul_zero,zero_add] at hy'
    exact h.not_ge (hy' ▸ mul_le_mul_of_nonneg_left (hq y hy.1 he.symm) hv.le)
  constructor
  · rcases hl with h|h
    · obtain ⟨e,he,hh⟩ := right h
      exact ⟨e,he,hz' ▸ F.span (a := a) (b := b) hh⟩
    · obtain ⟨e,he,hh⟩ := top h
      exact ⟨e,he,hy' ▸ F.span (a := a) (b := b) hh⟩
  · intro h₁ h₂
    obtain ⟨e,he,he'⟩ := right h₁
    obtain ⟨g,hg,hg'⟩ := top h₂
    have hne : e ≠ g := by
      rintro rfl
      have eq := F.unique hn he' hg' hz' hy'
      rw [← eq] at hyy
      unfold dot at hx' hz'
      nlinarith only [hx',hz',mul_pos hu (sub_pos.mpr hzx),mul_pos hv (sub_pos.mpr hyy)]
    refine ⟨{e,g},Finset.insert_subset he (Finset.singleton_subset_iff.mpr hg),by simp [hne],?_⟩
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl|h
    · exact hz' ▸ F.span (a := a) (b := b) he'
    · rw [Finset.mem_singleton.mp h,← hy']
      exact F.span hg'

theorem support (hu : 0 < a) (hv : 0 < b) {w : Plane} (hw : w ∈ body S) :
    2 * F.dot a b w ≤ F.width P S a b + F.width P S a (-b) := by
  obtain ⟨p,hp,q,hq,hp',hq',h₁,h₂⟩ := H.intercepts
  linarith only [H.positive_width P ha hu hv h₁ h₂ hw,H.mixed_width P ha hu hv hp hq hp' hq']

end Sector
end FourEqualAreas.Frame
