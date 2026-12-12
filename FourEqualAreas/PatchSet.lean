import FourEqualAreas.ShadowBound

/-! A cut can group any collection of the original components. Except for
finitely many levels, a coordinate attained in the compact union is already
attained inside a component, by connectedness of each component. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace FourEqualAreas
variable {A : Cells} {D : ∀ i, Division (A i)}

theorem coord_cont (i : Fin 2) : Continuous (fun z : Plane => z i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i

def body (S : Finset (Piece D)) := patchUnion (S : Set (Piece D))
def bulk (S : Finset (Piece D)) := ⋃ c ∈ S, piece c
def mass (S : Finset (Piece D)) := ∑ c ∈ S, (D c.1).color.size c.2

variable {S T : Finset (Piece D)} {x : Plane}

theorem body_mem : x ∈ body S ↔ ∃ c ∈ S, x ∈ closure (piece c) := by simp [body,patchUnion]

theorem bulk_mem : x ∈ bulk S ↔ ∃ c ∈ S, x ∈ piece c := by simp [bulk]

theorem body_mono (h : S ⊆ T) : body S ⊆ body T := by
  intro z hz
  obtain ⟨c,hc,he⟩ := body_mem.mp hz
  exact body_mem.mpr ⟨c,h hc,he⟩

theorem body_closed (S : Finset (Piece D)) : IsClosed (body S) := patchUnion_closed _

theorem body_square (S : Finset (Piece D)) : body S ⊆ square := by
  intro z hz
  obtain ⟨c,_,he⟩ := body_mem.mp hz
  exact closure_minimal ((piece_inside c).trans interior_subset) square_compact.isClosed he

theorem body_compact (S : Finset (Piece D)) : IsCompact (body S) :=
  square_compact.of_isClosed_subset (body_closed S) (body_square S)

theorem bulk_inside (S : Finset (Piece D)) : bulk S ⊆ interior square ∩ body S := by
  intro z hz
  obtain ⟨c,hc,he⟩ := bulk_mem.mp hz
  exact ⟨piece_inside c he,body_mem.mpr ⟨c,hc,subset_closure he⟩⟩

theorem bulk_nonempty (h : S.Nonempty) : (bulk S).Nonempty := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨z,hz⟩ := piece_nonempty c
  exact ⟨z,bulk_mem.mpr ⟨c,hc,hz⟩⟩

theorem body_cover (ha : Admissible A) (S : Finset (Piece D)) :
    square ⊆ body S ∪ body Sᶜ := by
  intro z hz
  obtain ⟨c,hc⟩ := mem_iUnion.mp (piece_cover D ha hz)
  by_cases h : c ∈ S
  · exact Or.inl (body_mem.mpr ⟨c,h,hc⟩)
  · exact Or.inr (body_mem.mpr ⟨c,Finset.mem_compl.mpr h,hc⟩)

theorem bulk_away (ha : Admissible A) (hx : x ∈ bulk S) : x ∉ body Sᶜ := by
  obtain ⟨c,hc,he⟩ := bulk_mem.mp hx
  intro h
  obtain ⟨d,hd,hf⟩ := body_mem.mp h
  have hn : c ≠ d := fun e => Finset.mem_compl.mp hd (e ▸ hc)
  exact disjoint_left.mp ((mesh_pieces_disjoint ha hn).closure_right (piece_open c)) he hf

theorem mass_nonneg (S : Finset (Piece D)) : 0 ≤ mass S :=
  Finset.sum_nonneg fun c _ => (D c.1).color.nonneg c.2

theorem bulk_volume (ha : Admissible A) (S : Finset (Piece D)) :
    volume (bulk S) = ENNReal.ofReal (mass S) := by
  have hd : (S : Set (Piece D)).PairwiseDisjoint piece :=
    fun _ _ _ _ hn => mesh_pieces_disjoint ha hn
  rw [bulk,measure_biUnion_finset hd (fun c _ => (piece_open c).measurableSet),mass,
    ENNReal.ofReal_sum_of_nonneg (fun c _ => (D c.1).color.nonneg c.2)]
  exact Finset.sum_congr rfl fun c _ => (D c.1).size c.2

def critical (D : ∀ i, Division (A i)) (j : Fin 2) :=
  ⋃ c : Piece D, {sInf ((fun z : Plane => z j) '' piece c),sSup ((fun z : Plane => z j) '' piece c)}

theorem critical_finite (D : ∀ i, Division (A i)) (j : Fin 2) :
    (critical D j).Finite := finite_iUnion fun _ => finite_singleton _ |>.insert _

theorem body_generic {j : Fin 2} {t : ℝ} (ht : t ∉ critical D j)
    (hx : x ∈ body S) (he : x j = t) : ∃ z ∈ bulk S, z j = t := by
  obtain ⟨c,hc,hx⟩ := body_mem.mp hx
  let f := fun z : Plane => z j
  let V := f '' piece c
  have hn : V.Nonempty := (piece_nonempty c).image _
  have hb : V ⊆ Icc 0 1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact interior_subset (piece_inside c hz) j
  have h₁ : t ≠ sInf V := fun h => ht (mem_iUnion.mpr ⟨c,Or.inl h⟩)
  have h₂ : t ≠ sSup V := fun h => ht (mem_iUnion.mpr ⟨c,Or.inr h⟩)
  have hh : t ∈ closure V := image_closure_subset_closure_image (coord_cont j) ⟨x,hx,he⟩
  have hm : t ∈ Icc (sInf V) (sSup V) :=
    closure_minimal (s := V) (t := Icc (sInf V) (sSup V)) (fun _ h => ⟨csInf_le (bddBelow_Icc.mono hb) h,
      le_csSup (bddAbove_Icc.mono hb) h⟩) isClosed_Icc hh
  obtain ⟨u,hu,hu'⟩ := exists_lt_of_csInf_lt hn (hm.1.lt_of_ne h₁.symm)
  obtain ⟨v,hv,hv'⟩ := exists_lt_of_lt_csSup hn (hm.2.lt_of_ne h₂)
  have hp : IsPreconnected V :=
    ((D c.1).connected c.2).isConnected.isPreconnected.image f (coord_cont j).continuousOn
  obtain ⟨z,hz,hz'⟩ := hp.ordConnected.out hu hv (show t ∈ Icc u v from ⟨hu'.le,hv'.le⟩)
  exact ⟨z,bulk_mem.mpr ⟨c,hc,hz⟩,hz'⟩

end FourEqualAreas
