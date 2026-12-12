import FourEqualAreas.Crossing
import FourEqualAreas.Network
import Mathlib.Topology.Connected.PathConnected

/-! A path-connected region assigned to each corner. If two regions share
an edge, a point of that edge can be reached from either region without
passing through any other labels. This rules out two opposite contacts. -/

noncomputable section
open Set

namespace FourEqualAreas

theorem joined_cross {U V : Set Plane} (hu : U ⊆ square) (hv : V ⊆ square)
    (h₁ : JoinedIn U (pt 0 0) (pt 1 1)) (h₂ : JoinedIn V (pt 1 0) (pt 0 1)) :
    (U ∩ V).Nonempty := by
  obtain ⟨p,hp⟩ := h₁
  obtain ⟨q,hq⟩ := h₂
  have hu' (s : ℝ) (hs : s ∈ Icc 0 1) : p.extend s ∈ U := by
    rw [p.extend_extends hs]
    exact hp _
  have hv' (s : ℝ) (hs : s ∈ Icc 0 1) : q.extend s ∈ V := by
    rw [q.extend_extends hs]
    exact hq _
  let P : Route (pt 0 0) (pt 1 1) :=
    ⟨p.extend, p.continuous_extend.continuousOn, fun s hs => hu (hu' s hs), p.extend_zero, p.extend_one⟩
  let Q : Route (pt 1 0) (pt 0 1) :=
    ⟨q.extend, q.continuous_extend.continuousOn, fun t ht => hv (hv' t ht), q.extend_zero, q.extend_one⟩
  obtain ⟨s,hs,t,ht,e⟩ := diagonals_cross P Q
  change p.extend s = q.extend t at e
  exact ⟨p.extend s,hu' s hs,e.symm ▸ hv' t ht⟩

namespace Lower

def corner : Idx → Plane := ![pt 0 0,pt 1 0,pt 1 1,pt 0 1]

/-- A point is usable by a collection of labels only if all cells incident
there belong to the collection. A multiway point contact never creates a
spurious path through just two regions. -/
def carrier (tags : Plane → Set Idx) (S : Set Idx) :=
  {z ∈ square | (tags z).Nonempty ∧ tags z ⊆ S}

theorem carrier_mono {tags : Plane → Set Idx} {S T : Set Idx} (h : S ⊆ T) :
    carrier tags S ⊆ carrier tags T :=
  fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.trans h⟩

/-- Each open cell is path connected. A positive contact gives a local
path from one open cell to the other that visits no third label. -/
structure ContactMap (N : Network) where
  tags : Plane → Set Idx
  connected : ∀ i, IsPathConnected (carrier tags {i})
  contact : ∀ i j, 0 < N.link i j →
    ∃ x ∈ carrier tags {i}, ∃ y ∈ carrier tags {j}, JoinedIn (carrier tags {i,j}) x y

theorem ContactMap.along {N : Network} (T : ContactMap N) {i j : Idx}
    (h : 0 < N.link i j) {a b : Plane}
    (ha : a ∈ carrier T.tags {i}) (hb : b ∈ carrier T.tags {j}) :
    JoinedIn (carrier T.tags {i,j}) a b := by
  obtain ⟨x,hx,y,hy,hp⟩ := T.contact i j h
  have h₁ := ((T.connected i).joinedIn a ha x hx).mono
    (carrier_mono (show ({i} : Set Idx) ⊆ {i,j} by simp))
  have h₂ := ((T.connected j).joinedIn y hy b hb).mono
    (carrier_mono (show ({j} : Set Idx) ⊆ {i,j} by simp))
  exact (h₁.trans hp).trans h₂

structure Placement (N : Network) extends ContactMap N where
  order : Equiv.Perm Idx
  vertex : ∀ i, corner i ∈ carrier tags {order i}

namespace Placement

variable {N : Network}

theorem join (T : Placement N) {i j : Idx} (h : 0 < N.link (T.order i) (T.order j)) :
    JoinedIn (carrier T.tags {T.order i,T.order j}) (corner i) (corner j) :=
  T.toContactMap.along h (T.vertex i) (T.vertex j)

theorem absent (T : Placement N) :
    N.link (T.order 0) (T.order 2) = 0 ∨ N.link (T.order 1) (T.order 3) = 0 := by
  by_contra! hn
  have hu := T.join (lt_of_le_of_ne (N.nonneg _ _) (Ne.symm hn.1))
  have hv := T.join (lt_of_le_of_ne (N.nonneg _ _) (Ne.symm hn.2))
  obtain ⟨z,hz,hz'⟩ := joined_cross (fun _ h => h.1) (fun _ h => h.1) hu hv
  obtain ⟨r,hr⟩ := hz.2.1
  have h₁ := hz.2.2 hr
  have h₂ := hz'.2.2 hr
  simp only [mem_insert_iff, mem_singleton_iff] at h₁ h₂
  rcases h₁ with h | h <;> rw [h] at h₂ <;> simp at h₂

end Placement
end Lower
end FourEqualAreas
