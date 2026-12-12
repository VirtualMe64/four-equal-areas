import FourEqualAreas.AvoidLabel

/-! A label meeting both of two opposite sides blocks any path transverse
to those sides through the other labels. -/

noncomputable section
open Set
namespace FourEqualAreas
open Lower

theorem axes_cross {U V : Set Plane} {a b x y : Plane} {i j : Fin 2}
    (hne : i ≠ j) (hu : U ⊆ square) (hv : V ⊆ square)
    (hp : JoinedIn U a b) (hq : JoinedIn V x y)
    (ha : a i = 0) (hb : b i = 1) (hx : x j = 0) (hy : y j = 1) :
    (U ∩ V).Nonempty := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  have h₁ (s : ℝ) (hs : s ∈ Icc 0 1) : p.extend s ∈ U := by
    rw [p.extend_extends hs]
    exact hp _
  have h₂ (s : ℝ) (hs : s ∈ Icc 0 1) : q.extend s ∈ V := by
    rw [q.extend_extends hs]
    exact hq _
  let f (z : ℝ × ℝ) := p.extend z.1 i - q.extend z.2 i
  let g (z : ℝ × ℝ) := q.extend z.2 j - p.extend z.1 j
  have hc (k : Fin 2) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) k
  have hf : Continuous f := ((hc i).comp (p.continuous_extend.comp continuous_fst)).sub
    ((hc i).comp (q.continuous_extend.comp continuous_snd))
  have hg : Continuous g := ((hc j).comp (q.continuous_extend.comp continuous_snd)).sub
    ((hc j).comp (p.continuous_extend.comp continuous_fst))
  have hF (t : ℝ) (ht : t ∈ Icc 0 1) : f (0,t) ≤ 0 ∧ 0 ≤ f (1,t) := by
    simp only [f,p.extend_zero,p.extend_one,ha,hb,sub_nonpos,sub_nonneg]
    exact hv (h₂ t ht) i
  have hG (s : ℝ) (hs : s ∈ Icc 0 1) : g (s,0) ≤ 0 ∧ 0 ≤ g (s,1) := by
    simp only [g,q.extend_zero,q.extend_one,hx,hy,sub_nonpos,sub_nonneg]
    exact hu (h₁ s hs) j
  obtain ⟨⟨s,t⟩,⟨hs,ht⟩,he,hk⟩ := Grid.miranda hf.continuousOn hg.continuousOn hF hG
  have eq : p.extend s = q.extend t := by
    ext k
    have hr : k = i ∨ k = j := by omega
    rcases hr with rfl | rfl
    · exact sub_eq_zero.mp he
    · exact (sub_eq_zero.mp hk).symm
  exact ⟨p.extend s,h₁ s hs,eq.symm ▸ h₂ t ht⟩

namespace EdgeMesh.Pairing
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D} (P : M.Pairing)
  (ha : PolygonPartition A)

theorem at_corner (t : Idx) : P.label ha t ∈ P.tags (corner t) := by
  obtain ⟨k,hk⟩ := (P.vertex ha t).2.1
  exact mem_singleton_iff.mp ((P.vertex ha t).2.2 hk) ▸ hk

theorem barrier {i j : Fin 2} (hij : i ≠ j) {a b : Idx} {k : Idx}
    (hn : ¬ P.network.separates k) (ha' : corner a i = 0) (hb : corner b i = 1)
    {x y : Plane} (hx : x ∈ square) (hy : y ∈ square)
    (hxk : k ∈ P.tags x) (hyk : k ∈ P.tags y) (hx' : x j = 0) (hy' : y j = 1) :
    k = P.label ha a ∨ k = P.label ha b := by
  by_contra! h
  obtain ⟨U,V,hu,hv,hd,hp,hq⟩ := P.disjoint_paths ha.admissible hn h.1.symm h.2.symm
    (P.vertex ha a) (P.vertex ha b) hx hy hxk hyk
  obtain ⟨z,hz,hz'⟩ := axes_cross hij hu hv hp hq ha' hb hx' hy'
  exact disjoint_left.mp hd hz hz'

theorem ordered (hn : ∀ k, ¬ P.network.separates k) (hc : ∀ k, P.count ha k = 1) :
    SideOrder P.tags false (P.label ha 0) (P.label ha 1) (P.label ha 2) (P.label ha 3) := by
  have hh := (P.label_bijective ha hc).2
  constructor
  · intro z hz h k hk
    obtain ⟨t,rfl⟩ := hh k
    have ht : t = 0 ∨ t = 1 ∨ corner t 1 = 1 := by
      fin_cases t <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
    rcases ht with rfl | rfl | he
    · exact Or.inl rfl
    · exact Or.inr rfl
    exact P.barrier ha (i := 0) (j := 1) (a := 0) (b := 1) (by decide) (hn _) rfl rfl
      hz (corner_inside t) hk (P.at_corner ha t) h he
  · intro z hz h k hk
    obtain ⟨t,rfl⟩ := hh k
    have ht : t = 1 ∨ t = 2 ∨ corner t 0 = 0 := by
      fin_cases t <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
    rcases ht with rfl | rfl | he
    · exact Or.inl rfl
    · exact Or.inr rfl
    exact P.barrier ha (i := 1) (j := 0) (a := 1) (b := 2) (by decide) (hn _) rfl rfl
      (corner_inside t) hz (P.at_corner ha t) hk he h
  · intro z hz h k hk
    obtain ⟨t,rfl⟩ := hh k
    have ht : t = 2 ∨ t = 3 ∨ corner t 1 = 0 := by
      fin_cases t <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
    rcases ht with rfl | rfl | he
    · exact Or.inl rfl
    · exact Or.inr rfl
    exact (P.barrier ha (i := 0) (j := 1) (a := 3) (b := 2) (by decide) (hn _) rfl rfl
      (corner_inside t) hz (P.at_corner ha t) hk he h).symm
  · intro z hz h k hk
    obtain ⟨t,rfl⟩ := hh k
    have ht : t = 3 ∨ t = 0 ∨ corner t 0 = 1 := by
      fin_cases t <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
    rcases ht with rfl | rfl | he
    · exact Or.inl rfl
    · exact Or.inr rfl
    exact (P.barrier ha (i := 1) (j := 0) (a := 0) (b := 3) (by decide) (hn _) rfl rfl
      hz (corner_inside t) hk (P.at_corner ha t) h he).symm

end EdgeMesh.Pairing
end FourEqualAreas
