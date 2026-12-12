import FourEqualAreas.Refill
import FourEqualAreas.EdgeMesh

/-! Replacing the contents of a square by parallel strips adds only
finitely many affine tests. The resulting subdivision can be relabeled
even if the closed strips have shared endpoints. -/
noncomputable section
open MeasureTheory Set Filter
namespace FourEqualAreas.Repair
open Arrangement

variable {A : Cells} {B : Tile}

theorem Tiling.unique_ae (h : Tiling A) :
    ∀ᵐ z ∂volume, z ∈ square → ∃! i, z ∈ A i := by
  have hc : square ≤ᵐ[volume] ⋃ i, A i := ae_le_set.mpr h.cover
  have hd : ∀ᵐ z ∂volume, ∀ i j, i ≠ j → z ∉ A i ∩ A j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · rw [ae_iff]
      simpa [hij] using h.overlap i j hij
  filter_upwards [hc,hd] with z hz h' hs
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hz hs)
  exact ⟨i,hi,fun j hj => by_contra fun hne => h' j i hne ⟨hj,hi⟩⟩

def answer {ι : Type} (L : ι → Line) (z : Plane) := fun j => (L j).form z ≤ (L j).d

theorem Tiling.arranged (h : Tiling A) {ι : Type} [Fintype ι] (L : ι → Line)
    (p : (ι → Prop) → Fin 4 → Prop)
    (he : ∀ᵐ z ∂volume, ∀ i, z ∈ A i ↔ z ∈ square ∧ p (answer L z) i) :
    polygonal A := by
  classical
  let e := Fintype.equivFin ι
  let label (u : ι → Prop) : Fin 4 := if h : ∃ i, p u i then h.choose else 0
  refine ⟨Fintype.card ι,fun k => (L (e.symm k)).a,fun k => (L (e.symm k)).b,
    fun k => (L (e.symm k)).d,fun v => label (v ∘ e),?_⟩
  intro i
  filter_upwards [he,h.unique_ae] with z hz hu
  have eq : (fun k => (L (e.symm k)).a*z 0 + (L (e.symm k)).b*z 1 ≤ (L (e.symm k)).d) ∘ e =
      answer L z := by
    funext k
    simp [answer,Line.form]
  change (z ∈ A i) = (z ∈ square ∧ label _ = i)
  rw [eq]
  apply propext
  by_cases hs : z ∈ square
  · obtain ⟨j,hj,hj'⟩ := hu hs
    have hn : ∃ i, p (answer L z) i := ⟨j,((hz j).mp hj).2⟩
    have hl : z ∈ A (label (answer L z)) := by
      apply (hz _).mpr
      exact ⟨hs,by unfold label; rw [dif_pos hn]; exact hn.choose_spec⟩
    exact ⟨fun hi => ⟨hs,(hj' _ hl).trans (hj' i hi).symm⟩,fun h => h.2 ▸ hl⟩
  · simp [hz i,hs]

def boxLines (a b c d : ℝ) : Fin 4 → Line :=
  ![⟨-1,0,-a⟩,⟨1,0,b⟩,⟨0,-1,-c⟩,⟨0,1,d⟩]

theorem rect_answers (a b c d : ℝ) (z : Plane) :
    z ∈ rect a b c d ↔ ∀ k, answer (boxLines a b c d) z k := by
  simp [rect,answer,boxLines,Line.form,Fin.forall_fin_succ,and_assoc]

namespace Bands
variable (R : Bands B)

theorem polygon (ha : Tiling A) (hp : polygonal A) : polygonal (R.fill A) := by
  obtain ⟨n,L,label,h⟩ := Arrangement.labels hp
  let J := Fin n ⊕ (Fin 4 ⊕ Fin 4 × Fin 4)
  let G : J → Line := Sum.elim L (Sum.elim (boxLines B.x (B.x+B.s) B.y (B.y+B.s))
    (fun p => boxLines (R.lo p.1) (R.hi p.1) B.y (B.y+B.s) p.2))
  let test (u : J → Prop) (i : Fin 4) :=
    (label (u ∘ Sum.inl) = i ∧ ¬ ∀ j, u (.inr (.inl j))) ∨ ∀ j, u (.inr (.inr (i,j)))
  apply (R.tiling ha).arranged G test
  have hh := eventually_all.mpr h
  filter_upwards [hh] with z hz i
  have ht : answer G z ∘ Sum.inl = pattern L z := by
    funext j
    exact propext sub_nonpos.symm
  have hb : z ∈ B.region ↔ ∀ j : Fin 4, answer G z (.inr (.inl j)) :=
    rect_answers _ _ _ _ z
  have hi : z ∈ R.strip i ↔ ∀ j : Fin 4, answer G z (.inr (.inr (i,j))) :=
    rect_answers _ _ _ _ z
  have hv : z ∈ A i ↔ z ∈ square ∧ label (pattern L z) = i := propext_iff.mp (hz i)
  change (z ∈ A i ∧ z ∉ B.region ∨ z ∈ R.strip i) ↔ _
  unfold test
  rw [ht,← hb,← hi,hv]
  have hs : z ∈ R.strip i → z ∈ square := fun h' => B.inside (R.inside i h')
  tauto

end Bands
end FourEqualAreas.Repair
