import FourEqualAreas.PatchIso

/-! A disconnected compact patch splits into strictly smaller patches
with no shared edge. Their areas and measured costs both add. -/
noncomputable section
open Set Real
namespace FourEqualAreas
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D}
  {S T : Finset (Piece D)}

theorem split_patch (hs : ¬ IsPreconnected (body S)) :
    ∃ U ⊂ S, ∃ V ⊂ S, S = U ∪ V ∧ Disjoint U V ∧ Disjoint (body U) (body V) := by
  classical
  rw [isPreconnected_closed_iff] at hs
  push_neg at hs
  obtain ⟨B,C,hb,hc,h,hb',hc',hd⟩ := hs
  let part (B : Set Plane) := S.filter fun c => (closure (piece c) ∩ B).Nonempty
  have sub (X : Set Plane) : part X ⊆ S := Finset.filter_subset _ _
  have he (c : Piece D) (hc' : c ∈ S) : closure (piece c) ⊆ body S :=
    fun _ hx => body_mem.mpr ⟨c,hc',hx⟩
  have dd : Disjoint (part B) (part C) := by
    apply Finset.disjoint_left.mpr
    intro c h₁ h₂
    obtain ⟨hm,h₁⟩ := Finset.mem_filter.mp h₁
    have hp : IsPreconnected (closure (piece c)) :=
      ((D c.1).connected c.2).isConnected.isPreconnected.closure
    obtain ⟨z,hz,hz'⟩ := isPreconnected_closed_iff.mp hp B C hb hc ((he c hm).trans h)
      h₁ (Finset.mem_filter.mp h₂).2
    exact (show (body S ∩ (B ∩ C)).Nonempty from ⟨z,he c hm hz,hz'⟩).ne_empty hd
  have ne (X : Set Plane) (hx : (body S ∩ X).Nonempty) : (part X).Nonempty := by
    obtain ⟨z,hz,hz'⟩ := hx
    obtain ⟨c,hm,hh⟩ := body_mem.mp hz
    exact ⟨c,Finset.mem_filter.mpr ⟨hm,z,hh,hz'⟩⟩
  obtain ⟨c,hc₁⟩ := ne B hb'
  obtain ⟨d,hd₁⟩ := ne C hc'
  refine ⟨part B,⟨sub B,fun ht => Finset.disjoint_left.mp dd (ht (sub C hd₁)) hd₁⟩,
    part C,⟨sub C,fun ht => Finset.disjoint_left.mp dd hc₁ (ht (sub B hc₁))⟩,
    ?_,dd,?_⟩
  · apply Finset.Subset.antisymm _ (Finset.union_subset (sub B) (sub C))
    intro k hk
    obtain ⟨z,hz⟩ := (piece_nonempty k).mono subset_closure
    rcases h (he k hk hz) with hu|hv
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk,z,hz,hu⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk,z,hz,hv⟩)
  · apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨u,hu,hu'⟩ := body_mem.mp hz
    obtain ⟨v,hv,hv'⟩ := body_mem.mp hz'
    rcases h (he u (sub B hu) hu') with h₁|h₂
    · exact Finset.disjoint_left.mp dd (Finset.mem_filter.mpr ⟨sub C hv,z,hv',h₁⟩) hv
    · exact Finset.disjoint_left.mp dd hu (Finset.mem_filter.mpr ⟨sub B hu,z,hu',h₂⟩)

namespace EdgeMesh.Pairing
variable (P : M.Pairing)

theorem cost_union (hd : Disjoint S T) :
    P.cost (S ∪ T) = P.cost S + P.cost T - 2 * ∑ c ∈ S, ∑ d ∈ T, P.weight c d := by
  have aux (U V : Finset (Piece D)) (hu : Disjoint U V) :
      P.cost U = (∑ c ∈ U, ∑ d ∈ (U ∪ V)ᶜ, P.weight c d) +
        ∑ c ∈ U, ∑ d ∈ V, P.weight c d := by
    have he : Uᶜ = (U ∪ V)ᶜ ∪ V := by
      ext c
      simp only [Finset.mem_union,Finset.mem_compl]
      exact ⟨fun h => or_iff_not_imp_right.mpr fun g t => t.elim h g,
        fun h => h.elim (fun g t => g (.inl t)) (fun g t => Finset.disjoint_left.mp hu t g)⟩
    have hh : Disjoint (U ∪ V)ᶜ V := Finset.disjoint_left.mpr fun _ h g =>
      Finset.mem_compl.mp h (Finset.mem_union_right _ g)
    rw [cost,he,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_union hh
  have h := aux T S hd.symm
  rw [Finset.union_comm T S,Finset.sum_comm (s := T) (t := S)] at h
  have hv : (∑ c ∈ S, ∑ d ∈ T, P.weight d c) = ∑ c ∈ S, ∑ d ∈ T, P.weight c d :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => P.symm _ _
  rw [hv] at h
  rw [aux S T hd,h,cost,Finset.sum_union hd]
  ring

theorem cost_separate (hd : Disjoint S T) (hs : Disjoint (body S) (body T)) :
    P.cost (S ∪ T) = P.cost S + P.cost T := by
  have he : (∑ c ∈ S, ∑ d ∈ T, P.weight c d) = 0 := by
    refine Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun d hd => ?_
    refine le_antisymm (le_of_not_gt ?_) (P.nonneg _ _)
    intro h
    obtain ⟨e,rfl,rfl⟩ := (P.positive _ _).mp h
    obtain ⟨z,hz⟩ := (M.edge e).infinite.nonempty
    have hz' : z ∈ (M.edge (P.mate e)).segment := P.common e ▸ hz
    exact disjoint_left.mp hs (body_mem.mpr ⟨_,hc,(StraightEdge.frontier_mem (M.bounds e) hz).1⟩)
      (body_mem.mpr ⟨_,hd,(StraightEdge.frontier_mem (M.bounds _) hz').1⟩)
  rw [P.cost_union hd,he,mul_zero,sub_zero]

theorem from_connected {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ T ⊆ S, T.Nonempty → IsPreconnected (body T) → √(k * mass T) ≤ P.cost T) :
    √(k * mass S) ≤ P.cost S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · simp [mass,cost]
    by_cases hp : IsPreconnected (body S)
    · exact h S (Finset.Subset.refl _) hn hp
    obtain ⟨U,hu,V,hv,eq,hd,hs⟩ := split_patch hp
    have hl := ih U hu (fun W hw => h W (hw.trans hu.1))
    have hr := ih V hv (fun W hw => h W (hw.trans hv.1))
    have he : mass S = mass U + mass V := by rw [eq,mass,mass,mass,Finset.sum_union hd]
    rw [he,eq,P.cost_separate hd hs,mul_add]
    refine le_trans ?_ (add_le_add hl hr)
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [add_sq,Real.sq_sqrt (mul_nonneg hk (mass_nonneg U)),
      Real.sq_sqrt (mul_nonneg hk (mass_nonneg V))]
    linarith only [mul_nonneg (Real.sqrt_nonneg (k*mass U)) (Real.sqrt_nonneg (k*mass V))]

end EdgeMesh.Pairing
end FourEqualAreas
