import FourEqualAreas.BoundarySides

/-! Construct all straight interior edges of a polygonal partition. The
same sign patterns index all components, so two edge interiors either
coincide or are disjoint. Each component loses only finitely many points. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace FourEqualAreas

structure EdgeList (E : Set Plane) where
  n : ℕ
  edge : Fin n → StraightEdge
  bounds : ∀ j, (edge j).Bounds E
  disjoint : Pairwise (Function.onFun Disjoint (fun j => (edge j).segment))
  complete : ((interior square ∩ frontier E) \ ⋃ j, (edge j).segment).Finite

def EdgeList.length {E : Set Plane} (F : EdgeList E) : ℝ := ∑ j, (F.edge j).len

theorem EdgeList.le_relative {E : Set Plane} (F : EdgeList E) (he : E ⊆ square) :
    ENNReal.ofReal F.length ≤ relative E :=
  EdgeLength.le_relative ⟨F.n,F.edge,F.bounds,F.disjoint,le_rfl⟩ he

structure EdgeMesh {A : Cells} (D : ∀ i, Division (A i)) where
  lists : ∀ i j, EdgeList ((D i).part j)
  aligned : ∀ i j k l m r,
    ((lists i j).edge k).segment = ((lists l m).edge r).segment ∨
    Disjoint ((lists i j).edge k).segment ((lists l m).edge r).segment

namespace Arrangement

theorem labels {A : Cells} (h : polygonal A) :
    ∃ (n : ℕ) (L : Fin n → Line) (label : (Fin n → Prop) → Fin 4),
    ∀ i, A i =ᵐ[volume] {z | z ∈ square ∧ label (pattern L z) = i} := by
  obtain ⟨n,a,b,d,label,ha⟩ := h
  let L : Fin n → Line := fun j => ⟨a j,b j,d j⟩
  refine ⟨n,L,label,fun i => (ha i).trans (Filter.Eventually.of_forall fun z => ?_)⟩
  have e : pattern L z = fun j => a j*z 0 + b j*z 1 ≤ d j := by
    funext j
    exact propext sub_nonpos
  exact congrArg (fun p => z ∈ square ∧ label p = i) e.symm

variable {n : ℕ} {L : Fin n → Line} {label : (Fin n → Prop) → Fin 4} {i : Fin 4}

theorem stratum_disjoint {p q : Fin n → Prop × Prop} (h : p ≠ q) :
    Disjoint (stratum L p) (stratum L q) :=
  disjoint_left.mpr fun _ hx hy => h (hx.2.symm.trans hy.2)

theorem component_list {E : Set Plane} (D : Division E) (j : Fin D.color.n)
    (he : E =ᵐ[volume] {z | z ∈ square ∧ label (pattern L z) = i}) :
    ∃ F : EdgeList (D.part j), ∀ k, ∃ p, (F.edge k).segment = stratum L p := by
  classical
  let P := signs L '' ((interior square ∩ frontier (D.part j)) \ vertices L)
  letI := (Set.toFinite P).fintype
  let e : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  have hh (k : Fin (Fintype.card P)) :
      ∃ S : StraightEdge, S.segment = stratum L (e k).val ∧ S.Bounds (D.part j) := by
    obtain ⟨x,⟨⟨hi,hx⟩,hv⟩,hs⟩ := (e k).property
    rw [← hs]
    exact boundary_stratum D he hx hi hv
  choose S hs hb using hh
  have hd : Pairwise (Function.onFun Disjoint (fun k => (S k).segment)) := by
    intro k l h
    change Disjoint (S k).segment (S l).segment
    rw [hs,hs]
    exact stratum_disjoint fun heq => h (e.injective (Subtype.ext heq))
  have hc : ((interior square ∩ frontier (D.part j)) \ ⋃ k, (S k).segment).Finite := by
    apply (vertices_finite L).subset
    rintro x ⟨hx,hn⟩
    by_contra hv
    let p : P := ⟨signs L x,⟨x,⟨hx,hv⟩,rfl⟩⟩
    apply hn
    refine mem_iUnion.mpr ⟨e.symm p,?_⟩
    rw [hs,e.apply_symm_apply]
    exact ⟨hx.1,rfl⟩
  exact ⟨⟨_,S,hb,hd,hc⟩,fun k => ⟨_,hs k⟩⟩

end Arrangement

open Arrangement

theorem polygonal.mesh {A : Cells} (ha : polygonal A) (D : ∀ i, Division (A i)) :
    Nonempty (EdgeMesh D) := by
  obtain ⟨_,L,_,he⟩ := labels ha
  choose F hF using fun i j => component_list (D i) j (he i)
  refine ⟨⟨F,?_⟩⟩
  intro i j k l m r
  obtain ⟨p,hp⟩ := hF i j k
  obtain ⟨q,hq⟩ := hF l m r
  rw [hp,hq]
  by_cases h : p = q
  · exact Or.inl (congrArg (stratum L) h)
  · exact Or.inr (stratum_disjoint h)

namespace EdgeMesh

variable {A : Cells} {D : ∀ i, Division (A i)} (M : EdgeMesh D)

/-- Each interface contributes its length on each incident component. -/
def length : ℝ := ∑ i, ∑ j, (M.lists i j).length

theorem le_relativeSum (ha : polygonal A) :
    ENNReal.ofReal M.length ≤ relativeSum A := by
  have hn (i : Fin 4) (j : Fin (D i).color.n) : 0 ≤ (M.lists i j).length :=
    Finset.sum_nonneg fun k _ => ((M.lists i j).edge k).length_pos.le
  rw [length, ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hn i j))]
  apply Finset.sum_le_sum
  intro i _
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hn i j)]
  exact (Finset.sum_le_sum fun j _ => (M.lists i j).le_relative ((D i).contained j)).trans
    ((D i).relative_additive ha).le

end EdgeMesh
end FourEqualAreas
