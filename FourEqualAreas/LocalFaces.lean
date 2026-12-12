import FourEqualAreas.LineArrangement
import FourEqualAreas.Division

/-! The regular open representative of a color is constant on both open
half-balls at every nonexceptional interior point. -/

noncomputable section
open Set MeasureTheory Metric Filter Topology

namespace FourEqualAreas.Arrangement

theorem open_le_closure {U V : Set Plane} (ho : IsOpen U) (h : U ≤ᵐ[volume] V) :
    U ⊆ closure V := by
  intro z hz
  by_contra hn
  have hpos := (ho.inter isClosed_closure.isOpen_compl).measure_pos volume
    (show (U ∩ (closure V)ᶜ).Nonempty from ⟨z,hz,hn⟩)
  exact hpos.ne' (measure_mono_null
    (show U ∩ (closure V)ᶜ ⊆ U \ V from fun _ hx => ⟨hx.1,fun h' => hx.2 (subset_closure h')⟩) (ae_le_set.mp h))

def uniform (S U : Set Plane) : Prop := S ⊆ U ∨ Disjoint S U

theorem uniform_of_ae {S U V : Set Plane} (hs : IsOpen S) (hu : IsOpen U)
    (hr : interior (closure U) = U) (he : U =ᵐ[volume] V)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ∈ V ↔ y ∈ V) : uniform S U := by
  by_cases h : ∃ x ∈ S, x ∈ V
  · obtain ⟨x,hx,hv⟩ := h
    have h' : S ≤ᵐ[volume] U := by
      filter_upwards [he] with y hy hys
      exact (propext_iff.mp hy).mpr ((hc x hx y hys).mp hv)
    exact Or.inl (hr ▸ interior_maximal (open_le_closure hs h') hs)
  · right
    apply Set.disjoint_left.mpr
    intro z hz hu'
    have hn : volume (S ∩ U) = 0 := measure_mono_null
      (show S ∩ U ⊆ U \ V from fun x hx => ⟨hx.2,fun hv => h ⟨x,hx.1,hv⟩⟩) (ae_eq_set.mp he).1
    exact ((hs.inter hu).measure_pos volume ⟨z,hz,hu'⟩).ne' hn

def pattern {n : ℕ} (L : Fin n → Line) (z : Plane) (j : Fin n) : Prop :=
  (L j).side z ≤ 0

def fixed {n : ℕ} (L : Fin n → Line) (x z : Plane) : Prop :=
  ∀ i, (L i).side x ≠ 0 → ((L i).side z ≤ 0 ↔ (L i).side x ≤ 0)

theorem agree {n : ℕ} {L : Fin n → Line} {M : Line} {x y z : Plane}
    (hr : ∀ i, (L i).side x = 0 → ∃ r, ∀ w, (L i).side w = r*M.side w)
    (hy : fixed L x y) (hz : fixed L x z)
    (hs : (M.side y < 0 ∧ M.side z < 0) ∨ (0 < M.side y ∧ 0 < M.side z)) :
    pattern L y = pattern L z := by
  funext i
  apply propext
  by_cases he : (L i).side x = 0
  · obtain ⟨r,h⟩ := hr i he
    unfold pattern
    rw [h,h]
    rcases hs with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · simp [mul_nonpos_iff, h₁.le,h₂.le,h₁.not_ge,h₂.not_ge]
    · simp [mul_nonpos_iff, h₁.le,h₂.le,h₁.not_ge,h₂.not_ge]
  · exact (hy i he).trans (hz i he).symm

def below (M : Line) := {y | M.form y < M.d}
def above (M : Line) := {y | M.d < M.form y}

theorem local_faces {A : Cells} (h : polygonal A) (i : Fin 4) {U : Set Plane}
    (hu : IsOpen U) (hr : interior (closure U) = U) (he : U =ᵐ[volume] A i) :
    ∃ V : Set Plane, V.Finite ∧ ∀ x ∈ interior square, x ∉ V →
    ∃ (M : Line) (r : ℝ), M.proper ∧ 0 < r ∧
      uniform (ball x r ∩ below M) U ∧ uniform (ball x r ∩ above M) U := by
  obtain ⟨n,a,b,d,label,ha⟩ := h
  let L : Fin n → Line := fun j => ⟨a j,b j,d j⟩
  have hlabel : U =ᵐ[volume] {z | z ∈ square ∧ label (pattern L z) = i} := by
    refine (he.trans (ha i)).trans (Filter.Eventually.of_forall fun z => ?_)
    have e : pattern L z = fun j => a j * z 0 + b j * z 1 ≤ d j := by
      funext j
      exact propext sub_nonpos
    exact congrArg (fun p => z ∈ square ∧ label p = i) e.symm
  refine ⟨vertices L, vertices_finite L, ?_⟩
  intro x hx hn
  obtain ⟨M,hp,_,hm⟩ := common_line L hn
  have hs : ∀ᶠ z in 𝓝 x, fixed L x z :=
    Filter.eventually_all.mpr fun j => (L j).stable x
  obtain ⟨r,hr',hball⟩ := Metric.eventually_nhds_iff.mp
    (hs.and (mem_interior_iff_mem_nhds.mp hx : ∀ᶠ z in 𝓝 x, z ∈ square))
  refine ⟨M,r,hp,hr',?_,?_⟩
  · apply uniform_of_ae (isOpen_ball.inter (isOpen_lt M.continuous continuous_const)) hu hr hlabel
    rintro y ⟨hy,h₁⟩ z ⟨hz,h₂⟩
    have ey := hball hy
    have ez := hball hz
    have e := agree hm ey.1 ez.1 (Or.inl ⟨sub_neg.mpr h₁,sub_neg.mpr h₂⟩)
    simp only [mem_setOf, e, ey.2, ez.2]
  · apply uniform_of_ae (isOpen_ball.inter (isOpen_lt continuous_const M.continuous)) hu hr hlabel
    rintro y ⟨hy,h₁⟩ z ⟨hz,h₂⟩
    have ey := hball hy
    have ez := hball hz
    have e := agree hm ey.1 ez.1 (Or.inr ⟨sub_pos.mpr h₁,sub_pos.mpr h₂⟩)
    simp only [mem_setOf, e, ey.2, ez.2]

end FourEqualAreas.Arrangement
