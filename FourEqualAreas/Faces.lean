import FourEqualAreas.Polygons
import FourEqualAreas.Slices
import Mathlib.Analysis.Convex.Measure
import Mathlib.Topology.Connected.LocPathConnected

/-! Replace the label on a finite arrangement by a regular open region
without changing it on a set of positive measure. This removes artificial
cracks that can be produced by arbitrary choices on the lines themselves. -/

noncomputable section
open MeasureTheory Set Real

namespace FourEqualAreas

theorem convex_square : Convex ℝ square := by
  intro x hx y hy a b ha hb hab i
  exact convex_Icc (𝕜 := ℝ) 0 1 (hx i) (hy i) ha hb hab

theorem linear_sign (a b d : ℝ) (p : Prop) :
    Convex ℝ {z : Plane | (a*z 0 + b*z 1 ≤ d) = p} := by
  let f : Plane → ℝ := fun z => a*z 0 + b*z 1
  have hf : IsLinearMap ℝ f := by
    constructor
    · intro x y
      simp [f]
      ring
    · intro c x
      simp [f]
      ring
  by_cases hp : p
  · simpa [f,hp] using convex_halfSpace_le hf d
  · simpa [f,hp] using convex_halfSpace_gt hf d

/-- A finite convex decomposition of a color before joining across edges. -/
structure Faces (E : Set Plane) where
  ι : Type
  finite : Finite ι
  face : ι → Set Plane
  convex : ∀ i, Convex ℝ (face i)
  inside : ∀ i, face i ⊆ square
  represents : E =ᵐ[volume] ⋃ i, face i

theorem polygonal.faces {A : Cells} (h : polygonal A) (i : Fin 4) : Nonempty (Faces (A i)) := by
  obtain ⟨n,a,b,d,label,he⟩ := h
  let J := {p : Fin n → Prop // label p = i}
  let cell (p : J) := square ∩ ⋂ j, {z : Plane | (a j*z 0 + b j*z 1 ≤ d j) = p.val j}
  refine ⟨⟨J, inferInstance, cell, fun p => convex_square.inter
    (convex_iInter fun j => linear_sign _ _ _ _), fun _ => inter_subset_left, ?_⟩⟩
  refine (he i).trans (Filter.Eventually.of_forall fun z => ?_)
  apply propext
  constructor
  · rintro ⟨hz,hl⟩
    exact mem_iUnion.mpr ⟨⟨fun j => a j*z 0 + b j*z 1 ≤ d j,hl⟩,hz,mem_iInter.mpr fun _ => rfl⟩
  · intro hz
    obtain ⟨p,hz,hs⟩ := mem_iUnion.mp hz
    have e : (fun j => a j*z 0 + b j*z 1 ≤ d j) = p.val :=
      funext fun j => mem_iInter.mp hs j
    exact ⟨hz, (congrArg label e).trans p.property⟩

namespace Faces

variable {E : Set Plane} (F : Faces E)

def openFaces := ⋃ i, interior (F.face i)
def region := interior (closure F.openFaces)

theorem open_subset : F.openFaces ⊆ F.region := by
  exact interior_maximal subset_closure (isOpen_iUnion fun _ => isOpen_interior)

theorem region_inside : F.region ⊆ square :=
  interior_subset.trans (closure_minimal
    (iUnion_subset fun i => interior_subset.trans (F.inside i)) square_compact.isClosed)

theorem regular : interior (closure F.region) = F.region := by
  apply Subset.antisymm
  · exact interior_mono (closure_minimal interior_subset isClosed_closure)
  · exact interior_maximal subset_closure isOpen_interior

theorem region_ae : F.region =ᵐ[volume] E := by
  letI := F.finite
  have h₀ : volume (⋃ i, frontier (F.face i)) = 0 :=
    measure_iUnion_null fun i => (F.convex i).addHaar_frontier volume
  refine Filter.EventuallyEq.trans ?_ F.represents.symm
  apply ae_eq_set.mpr
  constructor
  · refine measure_mono_null ?_ h₀
    rintro z ⟨hz,hn⟩
    have hc : z ∈ closure (⋃ i, F.face i) :=
      closure_mono (iUnion_mono fun _ => interior_subset) (interior_subset hz)
    rw [closure_iUnion_of_finite] at hc
    obtain ⟨i,hi⟩ := mem_iUnion.mp hc
    exact mem_iUnion.mpr ⟨i,hi,fun hh => hn (mem_iUnion.mpr ⟨i,interior_subset hh⟩)⟩
  · refine measure_mono_null ?_ h₀
    rintro z ⟨hz,hn⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨i,subset_closure hi,
      fun hh => hn (F.open_subset (mem_iUnion.mpr ⟨i,hh⟩))⟩

end Faces
end FourEqualAreas
