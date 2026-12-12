import FourEqualAreas.LineSlice

/-! Group points with identical signs, distinguishing equality from either
strict inequality. The nonzero signs prescribe an open convex neighborhood. -/

noncomputable section
open Set MeasureTheory

namespace FourEqualAreas.Arrangement

variable {n : ℕ}

def Line.zone (M : Line) (x : Plane) : Set Plane :=
  {z | (M.side x < 0 → M.side z < 0) ∧ (0 < M.side x → 0 < M.side z)}

theorem Line.zone_properties (M : Line) (x : Plane) :
    IsOpen (M.zone x) ∧ Convex ℝ (M.zone x) := by
  rcases lt_trichotomy (M.side x) 0 with h | h | h
  · have he : M.zone x = below M := by
      ext z
      simp [zone, h, h.not_gt, below, show M.side z < 0 ↔ M.form z < M.d from sub_neg]
    rw [he]
    exact ⟨isOpen_lt M.continuous continuous_const,convex_halfSpace_lt M.linear _⟩
  · have he : M.zone x = univ := by ext z; simp [zone,h]
    rw [he]
    exact ⟨isOpen_univ,convex_univ⟩
  · have he : M.zone x = above M := by
      ext z
      simp [zone, h, h.not_gt, above, show 0 < M.side z ↔ M.d < M.form z from sub_pos]
    rw [he]
    exact ⟨isOpen_lt continuous_const M.continuous,convex_halfSpace_gt M.linear _⟩

def band (L : Fin n → Line) (x : Plane) :=
  interior square ∩ ⋂ j, (L j).zone x

theorem band_open (L : Fin n → Line) (x : Plane) : IsOpen (band L x) :=
  isOpen_interior.inter (isOpen_iInter_of_finite fun j => ((L j).zone_properties x).1)

theorem band_convex (L : Fin n → Line) (x : Plane) : Convex ℝ (band L x) :=
  convex_square.interior.inter (convex_iInter fun j => ((L j).zone_properties x).2)

theorem band_mem (L : Fin n → Line) {x : Plane} (hx : x ∈ interior square) : x ∈ band L x :=
  ⟨hx,mem_iInter.mpr fun _ => ⟨id,id⟩⟩

theorem band_fixed {L : Fin n → Line} {x z : Plane} (h : z ∈ band L x) : fixed L x z := by
  intro i hi
  have hu := mem_iInter.mp h.2 i
  rcases lt_or_gt_of_ne hi with hx | hx
  · exact iff_of_true (hu.1 hx).le hx.le
  · exact iff_of_false (hu.2 hx).not_ge hx.not_ge

def signs (L : Fin n → Line) (z : Plane) (j : Fin n) : Prop × Prop :=
  ((L j).side z < 0,0 < (L j).side z)

def stratum (L : Fin n → Line) (p : Fin n → Prop × Prop) :=
  {z ∈ interior square | signs L z = p}

theorem stratum_eq {L : Fin n → Line} {x : Plane} {i : Fin n}
    (hx : x ∉ vertices L) (hp : (L i).proper) (ha : (L i).side x = 0) :
    stratum L (signs L x) = band L x ∩ (L i).level := by
  ext z
  constructor
  · rintro ⟨hz,he⟩
    have hs (j : Fin n) :
        ((L j).side z < 0 ↔ (L j).side x < 0) ∧ (0 < (L j).side z ↔ 0 < (L j).side x) := by
      simpa only [signs,Prod.mk.injEq,eq_iff_iff] using congrFun he j
    refine ⟨⟨hz,mem_iInter.mpr fun j => ⟨(hs j).1.mpr,(hs j).2.mpr⟩⟩,?_⟩
    have h := hs i
    rw [ha] at h
    exact sub_eq_zero.mp (le_antisymm (le_of_not_gt fun h' => lt_irrefl _ (h.2.mp h'))
      (le_of_not_gt fun h' => lt_irrefl _ (h.1.mp h')))
  · rintro ⟨hz,hm⟩
    refine ⟨hz.1,funext fun j => ?_⟩
    have hu := mem_iInter.mp hz.2 j
    rcases lt_trichotomy ((L j).side x) 0 with h | h | h
    · simp [signs,h,h.not_gt,hu.1 h,(hu.1 h).not_gt]
    · have hd : (L i).det (L j) = 0 := by
        by_contra hn
        exact hx (mem_iUnion₂.mpr ⟨i,j,ha,h,hn⟩)
      obtain ⟨r,hr⟩ := Line.proportional hp ha h hd
      have h₀ : (L i).side z = 0 := sub_eq_zero.mpr hm
      simp only [signs, h, hr z, h₀, mul_zero]
    · simp [signs,h,h.not_gt,hu.2 h,(hu.2 h).not_gt]

end FourEqualAreas.Arrangement
