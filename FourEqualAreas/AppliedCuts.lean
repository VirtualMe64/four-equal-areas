import FourEqualAreas.ShortCut

/-! Specialize the arbitrary cut theorem to all three cut estimates in
the reduction. The cornerless case uses the two-exit version. -/
noncomputable section
open Real Finset
namespace FourEqualAreas.EdgeMesh.Pairing
open Lower
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D} (P : M.Pairing)

theorem component_profile (ha : Admissible A) (i : Idx) (j : Fin (D i).color.n) :
    profile ((D i).color.size j) ≤ ∑ d, P.weight ⟨i,j⟩ d := by
  let c : Piece D := ⟨i,j⟩
  have h := P.square_profile ha {c}
  rw [mass,sum_singleton,cost,sum_singleton] at h
  have he := sum_compl_add_sum {c} (P.weight c)
  rw [sum_singleton,P.same_color (c := c) (d := c) rfl,add_zero] at he
  exact h.trans he.le

theorem member_cost (i : Idx) : P.cost (P.members i) = P.network.p i := by
  rw [cost,P.network_row]
  refine sum_congr rfl fun c hc => ?_
  have he : (P.members i)ᶜ = univ.filter (fun d => P.owner d ≠ i) := by
    ext d
    simp [members]
  rw [he,sum_filter]
  have hh := (mem_filter.mp hc).2
  refine sum_congr rfl fun d _ => ?_
  rw [kept,hh]
  by_cases h : P.owner d = i
  · simp [h]
  · simp [h,Ne.symm h]

theorem single_profile (ha : Admissible A) (i : Idx) :
    profile (P.area i) ≤ P.network.p i :=
  (P.square_profile ha (P.members i)).trans_eq (P.member_cost i)

theorem pair_profile (ha : Admissible A) (i j : Idx) (hn : i ≠ j) :
    profile (P.area i + P.area j) ≤ P.network.cut i j := by
  have hd : Disjoint (P.members i) (P.members j) :=
    disjoint_left.mpr fun _ hi hj => hn ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have hl : (∑ c ∈ P.members i, ∑ d ∈ P.members j, P.weight c d) = P.network.link i j := by
    refine sum_congr rfl fun c hc => sum_congr rfl fun d hd => ?_
    rw [kept,(mem_filter.mp hc).2,(mem_filter.mp hd).2,if_neg hn]
  have h := P.square_profile ha (P.members i ∪ P.members j)
  rw [mass,sum_union hd,P.cost_union hd,P.member_cost,P.member_cost,hl] at h
  exact h

theorem member_iff {i : Idx} {z : Plane} : z ∈ body (P.members i) ↔ i ∈ P.tags z := by
  rw [body_mem]
  constructor
  · rintro ⟨c,hc,h⟩
    exact ⟨c,h,(mem_filter.mp hc).2⟩
  · rintro ⟨c,h,he⟩
    exact ⟨c,mem_filter.mpr ⟨mem_univ _,he⟩,h⟩

theorem lateral_walls {r : Idx} (hs : P.onOneSide r) :
    ∃ i j : Fin 2, i ≠ j ∧ Walls (P.members r) i 2 ∧ ∃ w, Miss (P.members r) j w := by
  have miss (i : Fin 2) (v : ℝ) (hv : v = 0 ∨ v = 1) (h : ¬ P.touches r i v) :
      Miss (P.members r) i v :=
    ⟨hv,fun z hz he => h ⟨hv,z,body_square _ hz,P.member_iff.mp hz,he⟩⟩
  have endwall (i : Fin 2) : ∃ w, Miss (P.members r) i w := by
    by_cases h : P.touches r i 0
    · exact ⟨1,miss i 1 (Or.inr rfl) fun g => zero_ne_one (hs i i 0 1 h g).2⟩
    · exact ⟨0,miss i 0 (Or.inl rfl) h⟩
  have walls (i : Fin 2) (h : ¬ ∃ w, P.touches r i w) : Walls (P.members r) i 2 :=
    Or.inr ⟨rfl,miss i 0 (Or.inl rfl) fun g => h ⟨0,g⟩,miss i 1 (Or.inr rfl) fun g => h ⟨1,g⟩⟩
  by_cases h : ∃ w, P.touches r 0 w
  · obtain ⟨w,hw⟩ := h
    refine ⟨1,0,by decide,walls 1 ?_,endwall 0⟩
    rintro ⟨v,hv⟩
    exact (by decide : (0 : Fin 2) ≠ 1) (hs 0 1 w v hw hv).1
  · exact ⟨0,1,by decide,walls 0 h,endwall 1⟩

theorem side_profile (ha : Admissible A) {r : Idx} (hs : P.onOneSide r) :
    √(2*π*P.area r) ≤ P.network.p r := by
  obtain ⟨i,j,hn,hw,w,hm⟩ := P.lateral_walls hs
  rw [← P.member_cost]
  apply P.from_connected (by positivity : (0:ℝ) ≤ 2*π)
  intro T ht ht' hc
  exact P.patch_iso ha hn (hm.mono ht) (hw.mono ht) ht' hc

theorem no_corner_cost (ha : PolygonPartition A) {r : Idx}
    (hn : ¬ P.network.separates r) (hc : P.count ha r = 0) :
    √(2*π*(D r).color.a) ≤ P.network.p r :=
  (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (P.contains r) (by positivity))).trans
    (P.side_profile ha.admissible (P.no_corners ha hn hc))

end FourEqualAreas.EdgeMesh.Pairing
