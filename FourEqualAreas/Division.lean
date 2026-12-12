import FourEqualAreas.Faces
import FourEqualAreas.Components

/-! A finite line arrangement supplies finitely many open connected components
per color, up to null sets, and a largest one. This directly constructs the
input to the component area calculations. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace FourEqualAreas

namespace Faces

variable {E : Set Plane} (F : Faces E)

def components := connectedComponentIn F.region '' F.region

theorem components_finite : F.components.Finite := by
  letI := F.finite
  have hf : (connectedComponentIn F.region '' F.openFaces).Finite := by
    rw [openFaces, image_iUnion]
    apply Set.finite_iUnion
    intro i
    apply Set.Subsingleton.finite
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have hi : interior (F.face i) ⊆ F.region :=
      (subset_iUnion _ i).trans F.open_subset
    exact connectedComponentIn_eq ((F.convex i).interior.isPreconnected.subset_connectedComponentIn
      hx hi hy)
  apply hf.subset
  rintro _ ⟨x,hx,rfl⟩
  have hc : x ∈ closure F.openFaces := interior_subset hx
  have ho : IsOpen (connectedComponentIn F.region x) := isOpen_interior.connectedComponentIn
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hc _ ho (mem_connectedComponentIn hx)
  exact ⟨y,hy',(connectedComponentIn_eq hy).symm⟩

theorem component_open {V : Set Plane} (h : V ∈ F.components) : IsOpen V := by
  obtain ⟨x,_,rfl⟩ := h
  exact isOpen_interior.connectedComponentIn

theorem component_paths {V : Set Plane} (h : V ∈ F.components) : IsPathConnected V := by
  apply (F.component_open h).isConnected_iff_isPathConnected.mp
  obtain ⟨x,hx,rfl⟩ := h
  exact isConnected_connectedComponentIn_iff.mpr hx

theorem component_inside {V : Set Plane} (h : V ∈ F.components) : V ⊆ F.region := by
  obtain ⟨x,_,rfl⟩ := h
  exact connectedComponentIn_subset _ _

theorem component_disjoint {U V : Set Plane} (hu : U ∈ F.components) (hv : V ∈ F.components)
    (hne : U ≠ V) : Disjoint U V := by
  obtain ⟨x,_,rfl⟩ := hu
  obtain ⟨y,_,rfl⟩ := hv
  exact Set.disjoint_left.mpr fun _ hx hy =>
    hne ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm)

end Faces

/-- The components of a single color. The union is regular open, so deleting
a line of zero area cannot artificially increase their number. -/
structure Division (E : Set Plane) where
  color : Lower.Color
  part : Fin color.n → Set Plane
  opened : ∀ j, IsOpen (part j)
  connected : ∀ j, IsPathConnected (part j)
  contained : ∀ j, part j ⊆ square
  disjoint : Pairwise (Function.onFun Disjoint part)
  regular : interior (closure (⋃ j, part j)) = ⋃ j, part j
  size : ∀ j, volume (part j) = ENNReal.ofReal (color.size j)
  cover : (⋃ j, part j) =ᵐ[volume] E

theorem Faces.divide {E : Set Plane} (F : Faces E) (hE : volume E = 1/4) :
    Nonempty (Division E) := by
  classical
  letI := F.components_finite.fintype
  let n := Fintype.card F.components
  let e : Fin n ≃ F.components := (Fintype.equivFin F.components).symm
  let part := fun j => (e j).val
  have hmem (j) : part j ∈ F.components := (e j).property
  have ho (j) : IsOpen (part j) := F.component_open (hmem j)
  have hd : Pairwise (Function.onFun Disjoint part) := by
    intro i j hne
    exact F.component_disjoint (hmem i) (hmem j) (fun h => hne (e.injective (Subtype.ext h)))
  have hs (j) : part j ⊆ square := (F.component_inside (hmem j)).trans F.region_inside
  have hU : (⋃ j, part j) = F.region := by
    refine Subset.antisymm (iUnion_subset fun j => F.component_inside (hmem j)) ?_
    intro x hx
    let V : F.components := ⟨connectedComponentIn F.region x,⟨x,hx,rfl⟩⟩
    apply mem_iUnion.mpr
    refine ⟨e.symm V,?_⟩
    unfold part
    rw [e.apply_symm_apply]
    exact mem_connectedComponentIn hx
  have hv (j) : volume (part j) ≠ ∞ :=
    measure_ne_top_of_subset (hs j) (by rw [square_volume]; simp)
  let f := fun j => (volume (part j)).toReal
  have hsum : (∑ j, f j) = 1/4 := by
    have hu := measure_iUnion (μ := volume) hd (fun j => (ho j).measurableSet)
    rw [tsum_fintype,hU,measure_congr F.region_ae,hE] at hu
    unfold f
    rw [← ENNReal.toReal_sum (fun j _ => hv j), ← hu]
    norm_num [ENNReal.toReal_div]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
    norm_num at hsum
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image _ f hne
  let C : Lower.Color := ⟨n,f,j,fun _ => ENNReal.toReal_nonneg,
    fun i => hj i (Finset.mem_univ i), hsum⟩
  refine ⟨⟨C,part,ho,fun i => F.component_paths (hmem i),hs,hd,?_,?_,?_⟩⟩
  · rw [hU,F.regular]
  · exact fun i => (ENNReal.ofReal_toReal (hv i)).symm
  · rw [hU]
    exact F.region_ae

theorem polygonal.divisions {A : Cells} (hp : polygonal A) (ha : Admissible A) :
    Nonempty (∀ i, Division (A i)) := by
  have h (i : Fin 4) : Nonempty (Division (A i)) := by
    obtain ⟨F⟩ := hp.faces i
    exact F.divide (ha.area i)
  exact ⟨fun i => (h i).some⟩

theorem PolygonPartition.divisions {A : Cells} (P : PolygonPartition A) :
    Nonempty (∀ i, Division (A i)) := P.finite.divisions P.admissible

end FourEqualAreas
