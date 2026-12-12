import FourEqualAreas.AdjacentCross

/-! For a nonseparating label without corners, all of its boundary
contacts, including isolated ones, lie on at most one side. -/

noncomputable section
open Set
namespace FourEqualAreas
open Lower
namespace EdgeMesh.Pairing

variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D} (P : M.Pairing)
  (ha : PolygonPartition A)

def touches (i : Idx) (k : Fin 2) (a : ℝ) : Prop :=
  (a = 0 ∨ a = 1) ∧ ∃ z ∈ square, i ∈ P.tags z ∧ z k = a

def onOneSide (i : Idx) : Prop :=
  ∀ k l a b, P.touches i k a → P.touches i l b → k = l ∧ a = b

theorem no_corners {i : Idx} (hn : ¬ P.network.separates i) (hc : P.count ha i = 0) :
    P.onOneSide i := by
  have hz (t : Idx) : P.label ha t ≠ i := by
    intro he
    have hm : t ∈ Finset.univ.filter (fun k => P.label ha k = i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
    rw [Finset.card_eq_zero.mp hc] at hm
    exact Finset.notMem_empty _ hm
  have opp (k : Fin 2) (h : P.touches i k 0) (g : P.touches i k 1) : False := by
    obtain ⟨_,x,hx,hxi,hx'⟩ := h
    obtain ⟨_,y,hy,hyi,hy'⟩ := g
    fin_cases k
    · exact (P.barrier ha (i := 1) (j := 0) (a := 0) (b := 3) (by decide) hn
        rfl rfl hx hy hxi hyi hx' hy').elim (hz 0).symm (hz 3).symm
    · exact (P.barrier ha (i := 0) (j := 1) (a := 0) (b := 1) (by decide) hn
        rfl rfl hx hy hxi hyi hx' hy').elim (hz 0).symm (hz 1).symm
  have same (k : Fin 2) (a b : ℝ) (h : P.touches i k a) (g : P.touches i k b) : a = b := by
    rcases h.1 with rfl|rfl <;> rcases g.1 with rfl|rfl
    · rfl
    · exact (opp k h g).elim
    · exact (opp k g h).elim
    · rfl
  have adj (a b : ℝ) (h : P.touches i 1 a) (g : P.touches i 0 b) : False := by
    obtain ⟨ha',x,hx,hxi,rfl⟩ := h
    obtain ⟨hb',y,hy,hyi,rfl⟩ := g
    have cross (p q : Idx) (hx' : x 1 = corner p 1) (hy' : y 0 = corner p 0)
        (he : ∀ k, corner p k = 0 ∧ corner q k = 1 ∨ corner p k = 1 ∧ corner q k = 0) :
        False := by
      obtain ⟨U,V,hu,hv,hd,hp,hq⟩ := P.disjoint_paths ha.admissible hn (hz p) (hz q)
        (P.vertex ha p) (P.vertex ha q) hx hy hxi hyi
      exact adjacent_cross hu hv hd hp hq he hx' hy'
    rcases ha' with h₀|h₀ <;> rcases hb' with h₁|h₁
    · apply cross 0 2 h₀ h₁
      intro k; fin_cases k <;> exact Or.inl ⟨rfl,rfl⟩
    · apply cross 1 3 h₀ h₁
      intro k; fin_cases k; exact Or.inr ⟨rfl,rfl⟩; exact Or.inl ⟨rfl,rfl⟩
    · apply cross 3 1 h₀ h₁
      intro k; fin_cases k; exact Or.inl ⟨rfl,rfl⟩; exact Or.inr ⟨rfl,rfl⟩
    · apply cross 2 0 h₀ h₁
      intro k; fin_cases k <;> exact Or.inr ⟨rfl,rfl⟩
  intro k l a b h g
  fin_cases k <;> fin_cases l
  · exact ⟨rfl,same 0 a b h g⟩
  · exact (adj b a g h).elim
  · exact (adj a b h g).elim
  · exact ⟨rfl,same 1 a b h g⟩

end EdgeMesh.Pairing
end FourEqualAreas
