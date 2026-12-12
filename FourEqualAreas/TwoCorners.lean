import FourEqualAreas.SliceExit

/-! If a nonseparating merged label has two corners, its interior edges
project across a full coordinate interval. This needs no arc hypothesis. -/

noncomputable section
open Set MeasureTheory
namespace FourEqualAreas
open Lower

private def bit (a : Idx) (k : Fin 2) : Bool :=
  if k = 0 then decide (a = 1 ∨ a = 2) else decide (a = 2 ∨ a = 3)

private theorem bit_value (a : Idx) (k : Fin 2) :
    corner a k = if bit a k then 1 else 0 := by
  fin_cases a <;> fin_cases k <;> rfl

theorem corner_axis {a b : Idx} (h : a ≠ b) :
    ∃ (k l : Fin 2) (p q : Idx), k ≠ l ∧ p ≠ a ∧ p ≠ b ∧ q ≠ a ∧ q ≠ b ∧
      corner p k = 0 ∧ corner q k = 1 ∧
      ((corner a k = 0 ∧ corner b k = 1) ∨ (corner b k = 0 ∧ corner a k = 1)) := by
  have hv : ∀ a b : Idx, a ≠ b → ∃ (k l : Fin 2) (p q : Idx), k ≠ l ∧
      p ≠ a ∧ p ≠ b ∧ q ≠ a ∧ q ≠ b ∧ bit p k = false ∧ bit q k = true ∧
      ((bit a k = false ∧ bit b k = true) ∨ (bit b k = false ∧ bit a k = true)) := by
    decide
  obtain ⟨k,l,p,q,hkl,hp,hp',hq,hq',he,hf,hg⟩ := hv a b h
  refine ⟨k,l,p,q,hkl,hp,hp',hq,hq',?_,?_,?_⟩
  · simp [bit_value,he]
  · simp [bit_value,hf]
  · rcases hg with ⟨ha,hb⟩ | ⟨hb,ha⟩ <;> simp [bit_value,ha,hb]

theorem coord_endpoints {k l : Fin 2} (hne : k ≠ l) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ∃ x ∈ square, ∃ y ∈ square, x k = t ∧ y k = t ∧ x l = 0 ∧ y l = 1 := by
  have ht' := Ioo_subset_Icc_self ht
  fin_cases k <;> fin_cases l
  · exact (hne rfl).elim
  · exact ⟨pt t 0,(square_iff _).mpr ⟨ht',le_rfl,zero_le_one⟩,pt t 1,
      (square_iff _).mpr ⟨ht',zero_le_one,le_rfl⟩,rfl,rfl,rfl,rfl⟩
  · exact ⟨pt 0 t,(square_iff _).mpr ⟨⟨le_rfl,zero_le_one⟩,ht'⟩,pt 1 t,
      (square_iff _).mpr ⟨⟨zero_le_one,le_rfl⟩,ht'⟩,rfl,rfl,rfl,rfl⟩
  · exact (hne rfl).elim

namespace EdgeMesh.Pairing
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D} (P : M.Pairing)
  (ha : PolygonPartition A)

include ha in
theorem full_projection {i : Idx} (k : Fin 2)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, ∃ j, j ≠ i ∧ t ∈ (fun z : Plane => z k) '' P.interfaceSet i j) :
    1 ≤ P.network.p i := by
  let I := Finset.univ.erase i
  have hs : Ioo (0:ℝ) 1 ⊆ ⋃ j ∈ I, (fun z : Plane => z k) '' P.interfaceSet i j := by
    intro t ht
    obtain ⟨j,hj,ht'⟩ := h t ht
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_erase_of_ne_of_mem hj (Finset.mem_univ _),ht'⟩
  have hn : 0 ≤ P.network.p i := Finset.sum_nonneg fun j _ => P.network.nonneg i j
  apply (ENNReal.ofReal_le_ofReal_iff hn).mp
  have he : P.network.p i = ∑ j ∈ I, P.network.link i j := by
    unfold I Network.p
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),P.network.zero,sub_zero]
  have hm := (measure_mono (μ := volume) hs).trans (measure_biUnion_finset_le _ _)
  rw [Real.volume_Ioo,sub_zero] at hm
  rw [he,ENNReal.ofReal_sum_of_nonneg (fun _ _ => P.network.nonneg _ _)]
  exact hm.trans (Finset.sum_le_sum fun j hj => P.projected_link ha.admissible
    (fun x y => PiLp.dist_apply_le x y k) (Finset.mem_erase.mp hj).1.symm)

theorem two_corners {i : Idx} (hn : ¬ P.network.separates i) (hc : P.count ha i = 2) :
    1 ≤ P.network.p i := by
  obtain ⟨a,b,hab,hpair⟩ := Finset.card_eq_two.mp hc
  have hh (s : Idx) : P.label ha s = i ↔ s = a ∨ s = b := by
    have he := Finset.ext_iff.mp hpair s
    simpa using he
  obtain ⟨k,l,p,q,hkl,hpa,hpb,hqa,hqb,hp,hq,hk⟩ := corner_axis hab
  have hpi : P.label ha p ≠ i := fun h => ((hh p).mp h).elim hpa hpb
  have hqi : P.label ha q ≠ i := fun h => ((hh q).mp h).elim hqa hqb
  have ha' := P.vertex ha a
  have hb' := P.vertex ha b
  rw [(hh a).mpr (Or.inl rfl)] at ha'
  rw [(hh b).mpr (Or.inr rfl)] at hb'
  apply P.full_projection ha k
  intro t ht
  have hv := (P.connected ha.admissible i).isConnected.isPreconnected
  have hf := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) k).continuousOn
    (s := carrier P.tags {i})
  have ht' : t ∈ (fun z : Plane => z k) '' carrier P.tags {i} := by
    rcases hk with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · apply hv.intermediate_value ha' hb' hf
      simp only [h₁,h₂]
      exact Ioo_subset_Icc_self ht
    · apply hv.intermediate_value hb' ha' hf
      simp only [h₁,h₂]
      exact Ioo_subset_Icc_self ht
  obtain ⟨x,hx,hx'⟩ := ht'
  obtain ⟨u,hu,v,hv',hu',hv'',h₀,h₁⟩ := coord_endpoints hkl ht
  by_cases hm : i ∈ P.tags u
  · have h : i ∉ P.tags v := fun h' =>
      (P.barrier ha hkl hn hp hq hu hv' hm h' h₀ h₁).elim hpi.symm hqi.symm
    exact P.slice_exit ha.admissible hkl ht hx hv' hx' hv'' h
  · exact P.slice_exit ha.admissible hkl ht hx hu hx' hu' hm

end EdgeMesh.Pairing
end FourEqualAreas
