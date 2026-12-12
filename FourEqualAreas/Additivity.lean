import FourEqualAreas.Blend
import FourEqualAreas.Junctions

/-! Additivity of relative perimeter over the connected components of
a polygonal color. The difficult direction uses the finite-contact lemma. -/

noncomputable section
open Set MeasureTheory Real
open scoped ENNReal

namespace FourEqualAreas

theorem relative_congr {E F : Set Plane} (h : E =ᵐ[volume] F) : relative E = relative F :=
  iSup_congr fun _ => congrArg ENNReal.ofReal (setIntegral_congr_set h)

theorem value_le (E : Set Plane) (X : InteriorTest) :
    ENNReal.ofReal (value E X) ≤ relative E :=
  le_iSup (fun Y : InteriorTest => ENNReal.ofReal (value E Y)) X

theorem value_union {E F : Set Plane} (he : E ⊆ square) (hf : F ⊆ square)
    (hd : Disjoint E F) (ho : IsOpen F) (X : InteriorTest) :
    value (E ∪ F) X = value E X + value F X :=
  setIntegral_union hd ho.measurableSet (inside_integrable (continuous_div X.property.1) he)
    (inside_integrable (continuous_div X.property.1) hf)

theorem union_test_bound {E F : Set Plane} (he : E ⊆ square) (hf : F ⊆ square)
    (hd : Disjoint E F) (ho : IsOpen E) (hu : IsOpen F)
    (ht : (interior square ∩ (closure E ∩ closure F)).Finite)
    (X Y : InteriorTest) :
    ENNReal.ofReal (value E X + value F Y) ≤ relative (E ∪ F) := by
  by_cases htop : relative (E ∪ F) = ∞
  · rw [htop]; exact le_top
  apply (ENNReal.ofReal_le_iff_le_toReal htop).mpr
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨X',hx,h₁⟩ := InteriorTest.avoid ht he X (half_pos hε)
  obtain ⟨Y',hy,h₂⟩ := InteriorTest.avoid ht hf Y (half_pos hε)
  obtain ⟨Z,hz,hz'⟩ := InteriorTest.stitch X' Y' hx hy
  have h := (ENNReal.ofReal_le_iff_le_toReal htop).mp (value_le (E ∪ F) Z)
  rw [value_union he hf hd hu, InteriorTest.value_congr ho hz, InteriorTest.value_congr hu hz'] at h
  linarith only [h,h₁,h₂]

theorem relative_union {E F : Set Plane} (he : E ⊆ square) (hf : F ⊆ square)
    (hd : Disjoint E F) (ho : IsOpen E) (hu : IsOpen F)
    (ht : (interior square ∩ (closure E ∩ closure F)).Finite) :
    relative (E ∪ F) = relative E + relative F := by
  letI : Nonempty InteriorTest := ⟨zeroTest⟩
  apply le_antisymm
  · refine iSup_le fun X => ?_
    change ENNReal.ofReal (value (E ∪ F) X) ≤ _
    rw [value_union he hf hd hu]
    exact ENNReal.ofReal_add_le.trans (add_le_add (value_le E X) (value_le F X))
  · apply ENNReal.iSup_add_iSup_le
    intro X Y
    obtain ⟨X',hx,h₁⟩ := positive_choice E X
    obtain ⟨Y',hy,h₂⟩ := positive_choice F Y
    change ENNReal.ofReal (value E X) + ENNReal.ofReal (value F Y) ≤ _
    rw [h₁,h₂, ← ENNReal.ofReal_add hx hy]
    exact union_test_bound he hf hd ho hu ht X' Y'

theorem Division.relative_additive {A : Cells} (ha : polygonal A) {i : Fin 4}
    (D : Division (A i)) : ∑ j, relative (D.part j) = relative (A i) := by
  classical
  let U (s : Finset (Fin D.color.n)) := ⋃ j ∈ s, D.part j
  have hop (s : Finset (Fin D.color.n)) : IsOpen (U s) :=
    isOpen_iUnion fun j => isOpen_iUnion fun _ => D.opened j
  have hsub (s : Finset (Fin D.color.n)) : U s ⊆ square :=
    iUnion_subset fun j => iUnion_subset fun _ => D.contained j
  have hsum (s : Finset (Fin D.color.n)) :
      ∑ j ∈ s, relative (D.part j) = relative (U s) := by
    induction s using Finset.induction_on with
    | empty =>
      simp [U, relative]
    | @insert j s hjs ih =>
      have he : U (insert j s) = D.part j ∪ U s := by
        simp only [U, Finset.set_biUnion_insert]
      have hn (k : Fin D.color.n) (hk : k ∈ s) : j ≠ k := fun h => hjs (h ▸ hk)
      have hd : Disjoint (D.part j) (U s) :=
        disjoint_iUnion_right.mpr fun k => disjoint_iUnion_right.mpr fun hk => D.disjoint (hn k hk)
      have ht : (interior square ∩ (closure (D.part j) ∩ closure (U s))).Finite := by
        have hcl : closure (U s) ⊆ ⋃ k ∈ s, closure (D.part k) := by
          apply closure_minimal
          · exact iUnion_mono fun _ => iUnion_mono fun _ => subset_closure
          · exact isClosed_biUnion_finset fun _ _ => isClosed_closure
        have hm : (⋃ k ∈ s, interior square ∩ (closure (D.part j) ∩ closure (D.part k))).Finite :=
          s.finite_toSet.biUnion fun k hk => D.finite_contacts ha (hn k hk)
        apply hm.subset
        rintro z ⟨hz,hj,hs⟩
        obtain ⟨k,hk,hz'⟩ := mem_iUnion₂.mp (hcl hs)
        exact mem_iUnion₂.mpr ⟨k,hk,hz,hj,hz'⟩
      rw [Finset.sum_insert hjs, ih, he, relative_union (D.contained j) (hsub s)
          hd (D.opened j) (hop s) ht]
  rw [hsum, ← relative_congr D.cover]
  simp [U]

end FourEqualAreas
