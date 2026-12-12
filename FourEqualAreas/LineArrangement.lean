import FourEqualAreas.Faces

/-! Away from finitely many intersections, all active lines in a finite
arrangement coincide. Redundant and constant inequalities are allowed. -/

noncomputable section
open Set MeasureTheory Metric Filter Topology

namespace FourEqualAreas.Arrangement

structure Line where
  a : ℝ
  b : ℝ
  d : ℝ

namespace Line

def form (L : Line) (z : Plane) := L.a*z 0 + L.b*z 1
def side (L : Line) (z : Plane) := L.form z - L.d
def proper (L : Line) : Prop := L.a ≠ 0 ∨ L.b ≠ 0
def det (L M : Line) := L.a*M.b - L.b*M.a
def joint (L M : Line) := {z | L.side z = 0 ∧ M.side z = 0 ∧ L.det M ≠ 0}

theorem linear (L : Line) : IsLinearMap ℝ L.form := by
  constructor
  · intro x y
    simp [form]
    ring
  · intro c x
    simp [form]
    ring

theorem continuous (L : Line) : Continuous L.form := by
  have he (i : Fin 2) : Continuous (fun z : Plane => z i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i
  exact (continuous_const.mul (he 0)).add (continuous_const.mul (he 1))

theorem side_continuous (L : Line) : Continuous L.side := L.continuous.sub continuous_const

theorem joint_small (L M : Line) : (L.joint M).Subsingleton := by
  rintro x ⟨hx,hx',hd⟩ y ⟨hy,hy',_⟩
  have h₁ : L.a*(x 0-y 0) + L.b*(x 1-y 1) = 0 := by
    unfold side form at hx hy
    linarith only [hx,hy]
  have h₂ : M.a*(x 0-y 0) + M.b*(x 1-y 1) = 0 := by
    unfold side form at hx' hy'
    linarith only [hx',hy']
  have e₁ : L.det M * (x 0-y 0) = 0 := by
    unfold det
    linear_combination M.b * h₁ - L.b * h₂
  have e₂ : L.det M * (x 1-y 1) = 0 := by
    unfold det
    linear_combination L.a * h₂ - M.a * h₁
  ext i
  fin_cases i
  · exact sub_eq_zero.mp ((mul_eq_zero.mp e₁).resolve_left hd)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp e₂).resolve_left hd)

theorem proportional {L M : Line} {x : Plane} (hp : L.proper) (hx : L.side x = 0)
    (hy : M.side x = 0) (hd : L.det M = 0) :
    ∃ r : ℝ, ∀ z, M.side z = r * L.side z := by
  unfold det at hd
  unfold side form at hx hy
  rcases hp with h | h
  · refine ⟨M.a/L.a, fun z => ?_⟩
    unfold side form
    apply mul_left_cancel₀ h
    rw [← mul_assoc, mul_div_cancel₀ _ h]
    linear_combination (z 1 - x 1) * hd + L.a * hy - M.a * hx
  · refine ⟨M.b/L.b, fun z => ?_⟩
    unfold side form
    apply mul_left_cancel₀ h
    rw [← mul_assoc, mul_div_cancel₀ _ h]
    linear_combination (x 0 - z 0) * hd + L.b * hy - M.b * hx

theorem stable (L : Line) (x : Plane) :
    ∀ᶠ z in 𝓝 x, L.side x ≠ 0 → (L.side z ≤ 0 ↔ L.side x ≤ 0) := by
  rcases lt_trichotomy (L.side x) 0 with h | h | h
  · filter_upwards [L.side_continuous.continuousAt.eventually (gt_mem_nhds h)] with z hz _
    exact iff_of_true (le_of_lt hz) h.le
  · exact Eventually.of_forall fun _ hn => (hn h).elim
  · filter_upwards [L.side_continuous.continuousAt.eventually (lt_mem_nhds h)] with z hz _
    exact iff_of_false (not_le.mpr hz) h.not_ge

end Line

variable {n : ℕ}

def vertices (L : Fin n → Line) := ⋃ i, ⋃ j, (L i).joint (L j)

theorem vertices_finite (L : Fin n → Line) : (vertices L).Finite :=
  finite_iUnion fun i => finite_iUnion fun j => ((L i).joint_small (L j)).finite

theorem common_line (L : Fin n → Line) {x : Plane} (hx : x ∉ vertices L) :
    ∃ M : Line, M.proper ∧ M.side x = 0 ∧
      ∀ i, (L i).side x = 0 → ∃ r, ∀ z, (L i).side z = r * M.side z := by
  by_cases he : ∃ j, (L j).proper ∧ (L j).side x = 0
  · obtain ⟨j,hj,h₀⟩ := he
    refine ⟨L j,hj,h₀,fun i hi => Line.proportional hj h₀ hi ?_⟩
    by_contra hn
    exact hx (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨i,h₀,hi,hn⟩⟩)
  · refine ⟨⟨1,0,x 0⟩,Or.inl one_ne_zero,by simp [Line.side,Line.form],?_⟩
    intro i hi
    have hf : ¬(L i).proper := fun hp => he ⟨i,hp,hi⟩
    simp only [Line.proper,not_or,ne_eq,not_not] at hf
    refine ⟨0,fun z => ?_⟩
    simp [Line.side, Line.form, hf.1, hf.2] at hi ⊢
    exact hi

end FourEqualAreas.Arrangement
