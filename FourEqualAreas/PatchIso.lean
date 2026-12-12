import FourEqualAreas.RimCover

/-! A connected compact patch missing an end wall satisfies the sharp
quadrant or half-plane estimate, according to how many lateral walls it
misses. Only actual cut edges are charged. -/
noncomputable section
open Set MeasureTheory Real
open scoped ENNReal
namespace FourEqualAreas
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D}
  {S : Finset (Piece D)} {i j : Fin 2} {m w : ℝ}

theorem null_levels (hij : i ≠ j) {E : Set ℝ} (he : E.Finite) :
    volume {x : Plane | x i ∈ E} = 0 := by
  have eq : {x : Plane | x i ∈ E} =
      (fun z : Plane => (z i,z j)) ⁻¹' (E ×ˢ (univ : Set ℝ)) := by ext; simp
  rw [eq,read_volume hij]
  change (volume.prod volume) _ = _
  rw [Measure.prod_prod,he.measure_zero volume,zero_mul]

theorem body_extremes (h : S.Nonempty) (j : Fin 2) :
    ∃ x ∈ body S, ∃ y ∈ body S, x j < y j ∧ ∀ z ∈ body S, z j ∈ Icc (x j) (y j) := by
  obtain ⟨c,hc⟩ := h
  have hn := piece_nonempty c
  have hs : piece c ⊆ body S := fun _ hx => body_mem.mpr ⟨c,hc,subset_closure hx⟩
  obtain ⟨x,hx,hx'⟩ := (body_compact S).exists_isMinOn (hn.mono hs) (coord_cont j).continuousOn
  obtain ⟨y,hy,hy'⟩ := (body_compact S).exists_isMaxOn (hn.mono hs) (coord_cont j).continuousOn
  refine ⟨x,hx,y,hy,?_,fun _ hz => ⟨hx' hz,hy' hz⟩⟩
  obtain ⟨z,hz,hz'⟩ := avoid_coordinate j (piece_open c) hn (finite_singleton x)
  exact lt_of_lt_of_le ((show x j ≤ z j from hx' (hs hz)).lt_of_ne
    (fun e => hz' ⟨x,rfl,e⟩)) (hy' (hs hz))

namespace EdgeMesh.Pairing
variable (P : M.Pairing)

theorem rim_area (ha : Admissible A) (hij : i ≠ j) (hw : Miss S j w)
    {b : ℝ} (hb : ∀ x ∈ body S, x j ∈ uIcc b w) :
    mass S ≤ ∑ e ∈ P.rim S, (M.edge e).amount i j b := by
  let E := (fun z : Plane => z i) '' M.exceptional
  have hs : bulk S ⊆ {x : Plane | x i ∈ E} ∪ ⋃ e ∈ P.rim S, (M.edge e).shadow i j b := by
    intro x hx
    by_cases h : x i ∈ E
    · exact Or.inl h
    obtain ⟨e,he,y,hy,hy',hy'',_⟩ := P.rim_exit ha hij hw hx h
    refine Or.inr (mem_iUnion₂.mpr ⟨e,he,(M.edge e).in_shadow hy hy'.symm ?_⟩)
    rcases mem_uIcc.mp (hb x (bulk_inside S hx).2) with h₁|h₁
    · rw [uIcc_of_le h₁.2] at hy''
      exact mem_uIcc_of_le h₁.1 hy''.1
    · rw [uIcc_of_ge h₁.1] at hy''
      exact mem_uIcc.mpr (Or.inr ⟨hy''.2,h₁.2⟩)
  have hm := (measure_mono (μ := volume) hs).trans (measure_union_le _ _)
  rw [bulk_volume ha,null_levels hij (show E.Finite from M.exceptional_finite.image _),zero_add] at hm
  have hn (e : M.Side) (_ : e ∈ P.rim S) := (M.edge e).amount_nonneg i j b
  apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg hn)).mp
  rw [ENNReal.ofReal_sum_of_nonneg hn]
  exact (hm.trans (measure_biUnion_finset_le _ _)).trans
    (Finset.sum_le_sum fun e _ => (M.edge e).shadow_bound hij b)

theorem patch_iso (ha : Admissible A) (hij : i ≠ j) (hw : Miss S j w)
    (hl : Walls S i m) (hn : S.Nonempty) (hp : IsPreconnected (body S)) :
    √(m*π*mass S) ≤ P.cost S := by
  obtain ⟨x,hx,y,hy,hxy,h⟩ := body_extremes hn j
  have hr : ∃ b d : ℝ, b ≠ d ∧ (fun z : Plane => z j) '' body S = uIcc b d ∧
      ∀ z ∈ body S, z j ∈ uIcc b w := by
    have eq : (fun z : Plane => z j) '' body S = Icc (x j) (y j) := by
      refine Subset.antisymm ?_ (hp.intermediate_value hx hy (coord_cont j).continuousOn)
      rintro _ ⟨z,hz,rfl⟩
      exact h z hz
    rcases hw.1 with rfl|rfl
    · refine ⟨y j,x j,hxy.ne',by rw [uIcc_of_ge hxy.le,eq],fun z hz => ?_⟩
      exact mem_uIcc.mpr (Or.inr ⟨(body_square S hz j).1,(h z hz).2⟩)
    · refine ⟨x j,y j,hxy.ne,by rw [uIcc_of_le hxy.le,eq],fun z hz => ?_⟩
      exact mem_uIcc_of_le (h z hz).1 (body_square S hz j).2
  obtain ⟨b,d,hbd,he,hb⟩ := hr
  obtain ⟨E,hE,hc⟩ := P.rim_cover ha hij hl
  rw [he] at hc
  rw [P.cost_rim]
  have hm : 0 ≤ m := by rcases hl with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  refine shadow_bound hij hbd hm (mass_nonneg S) ?_ hE hc (P.rim_area ha hij hw hb)
  intro e he'
  rw [← he]
  obtain ⟨hs,hd⟩ := P.rim_endpoints he'
  exact ⟨⟨_,hs,rfl⟩,⟨_,hd,rfl⟩⟩

end EdgeMesh.Pairing
end FourEqualAreas
